#!/usr/bin/env bash
# CI gate (Lean job): the committed hardware expectations are bound to the current Lean models.
#  1. Each expectation file records ci/model_hash.py of its model's source closure, the pinned
#     AlphaProof commit and toolchain; the recorded hash must equal the recomputed one. Any change to
#     a model therefore fails CI until the expectations are regenerated with the script named below.
#  2. Independently of the hash, a sample is regenerated from the freshly built model executables and
#     compared: chunk 0 (the directed cases), the last chunk and 2 further chunks of every FP form and
#     every data-path program (the 2 rotate: chosen from the commit hash, so successive commits
#     check different chunks), and for torch.sum the full case-file sha256 plus the model's results on
#     20,000 leading cases and on every 4999th case.
#  Without arguments this is a recorded hash plus a sample (the fast path): a model change committed
#  together with a hand-edited hash line is caught only if a sampled chunk differs. Therefore CI runs
#  the FULL mode whenever the model dependencies or expectation files differ from those of every
#  commit whose full regeneration passed (ci/model_deps_changed.sh against the marker branches
#  ci-results/model-full-ok-<sha>; job model-deps in .github/workflows/ci.yml), weekly, and on manual
#  dispatch:
#    ci/check_model_binding.sh --full K M   regenerates every chunk c with c mod M = K (all chunks
#                                           over K = 0..M-1), and with K = 0 the whole torch.sum
#                                           model output, and compares each with the committed digest.
#  Regenerating the expectations themselves: tests/fp_cosim/model_digests.sh, prog_model_digests.sh,
#  tests/conformance/model_outputs.sh.
# Exit status 0 iff everything matches. Needs: lake build fp_cosim_model prog_cosim_model torchsum_model.
set -euo pipefail
cd "$(dirname "$0")/.."
full=0; shard=0; nshards=1
if [ "${1:-}" = "--full" ]; then full=1; shard=${2:?K}; nshards=${3:?M}; fi
. tests/fp_cosim/params.sh
fail=0
bad() { echo "MODEL-BINDING FAIL: $*"; fail=1; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT

rec() { sed -n 's/^#\{0,1\} *model-hash \([0-9a-f]\{64\}\).*/\1/p' "$1" | head -1; }
chk() {  # chk FILE ROOT [EXTRA...]  -- regenerate with: $REGEN
  local f=$1; shift; local want have
  want=$(rec "$f"); have=$(python3 ci/model_hash.py "$@")
  if [ "$want" = "$have" ]; then echo "model hash ok: $f ($have)"
  else bad "$f records model hash '${want}', current model is $have"; fi
}
chk tests/fp_cosim/digests.txt CosimExt                                  # tests/fp_cosim/model_digests.sh
chk tests/fp_cosim/prog_digests.txt ProgCosim tests/fp_cosim/progs.txt   # tests/fp_cosim/prog_model_digests.sh
chk tests/conformance/model_digests.txt TorchSumModel                    # tests/conformance/model_outputs.sh

bin=.lake/build/bin
cc -O2 -Wall -o "$work/gen" tests/fp_cosim/gen.c
cc -O2 -Wall -o "$work/pgen" tests/fp_cosim/pgen.c
nch=$(( (FP_COSIM_N + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK ))
rev=$(git rev-parse HEAD 2>/dev/null || echo 0)
pick() {  # pick NAME NCHUNKS: chunk 0, the last chunk and 2 chunks chosen from the commit hash
  python3 -c "import hashlib,sys; n=int(sys.argv[2]); h=lambda k: int(hashlib.sha256(('%s %s %d' % (sys.argv[3], sys.argv[1], k)).encode()).hexdigest(), 16) % n; print(*sorted({0, n - 1, h(0), h(1)}))" "$1" "$2" "$rev"
}
chunks() {  # chunks NAME NCHUNKS: the chunks this run checks
  if (( full )); then seq "$shard" "$nshards" $(( $2 - 1 )); else pick "$1" "$2"; fi
}
one() {  # one fp|prog NAME CHUNK N: regenerate one chunk and compare with the committed digest
  # Runs under xargs in a fresh `bash -c`, so it sets its own strict mode, and checks the status of
  # every generator and model run explicitly: a crash, a nonzero exit or empty output fails the chunk
  # (round-3 R3-3).
  set -euo pipefail
  local kind=$1 name=$2 c=$3 n=$4 start cnt in out dig got exp model gen
  start=$((c * FP_COSIM_CHUNK)); cnt=$FP_COSIM_CHUNK; (( start + cnt > n )) && cnt=$((n - start))
  in=$(mktemp -p "$work"); out=$(mktemp -p "$work")
  if [ "$kind" = fp ]; then gen="$work/gen"; model=("$bin/fp_cosim_model" "$name"); dig=tests/fp_cosim/digests.txt
  else gen="$work/pgen"; model=("$bin/prog_cosim_model" tests/fp_cosim/progs.txt "$name"); dig=tests/fp_cosim/prog_digests.txt; fi
  if ! "$gen" "$name" "$FP_COSIM_SEED" "$start" "$cnt" > "$in" || [ ! -s "$in" ]; then
    echo "MODEL-BINDING FAIL: $kind $name chunk $c: the generator failed"; rm -f "$in" "$out"; return 1; fi
  if ! "${model[@]}" < "$in" > "$out" || [ ! -s "$out" ]; then
    echo "MODEL-BINDING FAIL: $kind $name chunk $c: the model run failed"; rm -f "$in" "$out"; return 1; fi
  got="$(sha256sum < "$in" | cut -c1-64) $(sha256sum < "$out" | cut -c1-64)"
  exp=$(awk -v f="$name" -v c="$c" '$1 == f && ($2 "") == (c "") { print $3, $4 }' "$dig")
  rm -f "$in" "$out"
  if [ -n "$exp" ] && [ "$got" = "$exp" ]; then echo "$kind sample ok: $name chunk $c"
  else echo "MODEL-BINDING FAIL: $kind $name chunk $c: model gives '$got', committed '$exp'"; return 1; fi
}
export -f one; export work bin FP_COSIM_CHUNK FP_COSIM_SEED
# Job enumeration, failing closed (round 4, B13): every chunk query runs as its own command with its
# status checked, and the resulting job list is checked against an expected count computed
# independently of the queries (full mode: arithmetic; sample mode: chunk 0 and the last chunk of
# every name must be present, at most 4 chunks per name, all in range). Round 5: in full mode each
# name's chunk list must EQUAL the arithmetic progression shard, shard+M, ... below NCHUNKS (right
# members, no duplicate, nothing missing), not merely have the right count; in sample mode no chunk
# may repeat. An enumeration failure and a recorded-hash mismatch are reported separately.
efail=0
ebad() { echo "MODEL-BINDING FAIL: $*"; efail=1; }
expect_full() {  # expect_full NCHUNKS: how many c in [0, NCHUNKS) have c mod nshards = shard
  if (( shard >= $1 )); then echo 0; else echo $(( ($1 - 1 - shard) / nshards + 1 )); fi; }
progression() {  # progression NCHUNKS: the c in [0, NCHUNKS) with c mod nshards = shard, by arithmetic
  local c out=""; for (( c = shard; c < $1; c += nshards )); do out+="$c "; done; echo "${out% }"; }
names=$(grep -v '^#' tests/fp_cosim/progs.txt | awk 'NF { print $1, $2 }') || ebad "cannot read progs.txt"
[ -n "$names" ] || ebad "progs.txt lists no programs"
: > "$work/jobs"; want_jobs=0
enum() {  # enum KIND NAME NCHUNKS N
  local kind=$1 name=$2 nc=$3 n=$4 cs
  if ! cs=$(chunks "$name" "$nc"); then ebad "chunk enumeration failed for $kind $name"; return; fi
  local got; got=$(wc -w <<< "$cs")
  if (( full )); then
    local e; e=$(expect_full "$nc"); want_jobs=$(( want_jobs + e ))
    [ "$got" = "$e" ] || ebad "$kind $name: $got chunks enumerated, $e expected for shard $shard of $nshards"
    local have want; have=$(echo $cs); want=$(progression "$nc")
    [ "$have" = "$want" ] || ebad "$kind $name: chunks '$have' enumerated, '$want' expected for shard $shard of $nshards"
  else
    want_jobs=$(( want_jobs + got ))
    grep -qw 0 <<< "$cs" && grep -qw "$(( nc - 1 ))" <<< "$cs" && (( got >= 1 && got <= 4 )) \
      || ebad "$kind $name: sample '$cs' lacks chunk 0 or the last chunk, or has a bad size"
    [ -z "$(tr ' ' '\n' <<< "$cs" | sort | uniq -d)" ] || ebad "$kind $name: sample '$cs' repeats a chunk"
  fi
  local c; for c in $cs; do
    [[ "$c" =~ ^[0-9]+$ ]] && (( c < nc )) || { ebad "$kind $name: chunk '$c' out of range"; continue; }
    echo "$kind $name $c $n" >> "$work/jobs"
  done
}
for form in $FP_COSIM_FORMS; do enum fp "$form" "$nch" "$FP_COSIM_N"; done
while read -r name n; do
  [[ "$n" =~ ^[0-9]+$ ]] || { ebad "progs.txt: bad count '$n' for $name"; continue; }
  enum prog "$name" $(( (n + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK )) "$n"
done <<< "$names"
[ "$(wc -l < "$work/jobs")" = "$want_jobs" ] || ebad "job list has $(wc -l < "$work/jobs") lines, $want_jobs expected"
(( efail == 0 )) || { echo "MODEL-BINDING FAIL: job enumeration failed; no chunk was run"; exit 1; }
(( fail == 0 )) || { echo "MODEL-BINDING FAIL: a recorded model hash differs from the current model (above); no chunk was run"; exit 1; }
# every committed chunk line is one that some shard checks: the digest files have exactly the chunk
# counts the parameters imply (so a missing or extra digest line cannot hide)
want_fp=$(( nch * $(wc -w <<< "$FP_COSIM_FORMS") ))
want_prog=$(grep -v '^#' tests/fp_cosim/progs.txt | awk -v k=$FP_COSIM_CHUNK 'NF { s += int(($2 + k - 1) / k) } END { print s }')
[ "$(grep -vc '^#' tests/fp_cosim/digests.txt)" = "$want_fp" ] || bad "digests.txt does not have $want_fp chunk lines"
[ "$(grep -vc '^#' tests/fp_cosim/prog_digests.txt)" = "$want_prog" ] || bad "prog_digests.txt does not have $want_prog chunk lines"
[ -s "$work/jobs" ] || bad "no chunks to check"
echo "checking $(wc -l < "$work/jobs") chunks ($([ $full = 1 ] && echo "full mode, shard $shard of $nshards" || echo sample)) on $(nproc) cores"
xargs -P "$(nproc)" -L 1 bash -c 'one "$@"' _ < "$work/jobs" > "$work/chunks.log" || fail=1
sort "$work/chunks.log"; grep -q "MODEL-BINDING FAIL" "$work/chunks.log" && fail=1
[ "$(grep -c "sample ok" "$work/chunks.log")" = "$(wc -l < "$work/jobs")" ] || bad "not every chunk reported ok"

d=tests/conformance/model_digests.txt
args=$(sed -n 's/^corpus gen_sum_cases.py //p' "$d")
python3 tests/conformance/gen_sum_cases.py $args > "$work/cases.txt"
[ "$(sha256sum < "$work/cases.txt" | cut -c1-64)" = "$(sed -n 's/^cases-sha256 //p' "$d")" ] \
  && echo "conformance case file sha256 ok" || bad "conformance case file differs from $d"
zcat tests/conformance/model_neonWheel.txt.gz > "$work/model.txt"
read -r _ _ osha olines < <(grep '^output neon-wheel ' "$d")
[ "$(sha256sum < "$work/model.txt" | cut -c1-64) $(wc -l < "$work/model.txt")" = "$osha $olines" ] \
  && echo "conformance committed output matches its digest" || bad "model_neonWheel.txt.gz does not match $d"
awk 'NR <= 20000 || NR % 4999 == 0' "$work/cases.txt" > "$work/sample.txt"
awk 'NR <= 20000 || NR % 4999 == 0' "$work/model.txt" > "$work/sample_exp.txt"
if (( full )) && [ "$shard" = 0 ]; then
  cp "$work/cases.txt" "$work/sample.txt"; cp "$work/model.txt" "$work/sample_exp.txt"; what="all"
else what="a sample of"; fi
"$bin/torchsum_model" --check --variant neon-wheel < "$work/sample.txt" > "$work/sample_got.txt"
cmp -s "$work/sample_got.txt" "$work/sample_exp.txt" \
  && echo "conformance ok on $what $(wc -l < "$work/sample.txt") cases" || bad "torchsum_model differs from committed output on $what the cases"

# T-10 cross-check: the compiled model reproduces the kernel-evaluated witnesses
# (TorchSum/Proofs/Witness.lean: w4_eval = 0x3F800003, w554_eval = 0x3F800122).
got=$(for n in 4 554; do python3 -c "print('W $n 3f800000' + ' 33800001' * ($n - 1))"; done \
  | "$bin/torchsum_model" --check --variant neon-wheel | tr '\n' ' ')
[ "$got" = "3f800003 3f800122 " ] && echo "compiled model = kernel-evaluated witnesses" \
  || bad "compiled torchsum_model gives '$got' on the Witness.lean inputs"

if (( fail )); then echo "model binding: FAIL"; exit 1; fi
echo "model binding: ok"
