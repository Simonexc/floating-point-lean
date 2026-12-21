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
#  This is a recorded hash plus a sample, not a full regeneration: a model change committed together
#  with a hand-edited hash line is caught only if a sampled chunk differs. Full regeneration:
#  tests/fp_cosim/model_digests.sh, prog_model_digests.sh, tests/conformance/model_outputs.sh.
# Exit status 0 iff everything matches. Needs: lake build fp_cosim_model prog_cosim_model torchsum_model.
set -euo pipefail
cd "$(dirname "$0")/.."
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
for form in $FP_COSIM_FORMS; do
  for c in $(pick "$form" "$nch"); do
    start=$((c * FP_COSIM_CHUNK)); cnt=$FP_COSIM_CHUNK; (( start + cnt > FP_COSIM_N )) && cnt=$((FP_COSIM_N - start))
    "$work/gen" "$form" "$FP_COSIM_SEED" "$start" "$cnt" > "$work/in"
    got="$(sha256sum < "$work/in" | cut -c1-64) $("$bin/fp_cosim_model" "$form" < "$work/in" | sha256sum | cut -c1-64)"
    exp=$(awk -v f="$form" -v c="$c" '$1 == f && $2 == c { print $3, $4 }' tests/fp_cosim/digests.txt)
    [ "$got" = "$exp" ] && echo "fp sample ok: $form chunk $c" || bad "fp $form chunk $c: model gives '$got', committed '$exp'"
  done
done
while read -r name n; do
  pn=$(( (n + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK ))
  for c in $(pick "$name" "$pn"); do
    start=$((c * FP_COSIM_CHUNK)); cnt=$FP_COSIM_CHUNK; (( start + cnt > n )) && cnt=$((n - start))
    "$work/pgen" "$name" "$FP_COSIM_SEED" "$start" "$cnt" > "$work/in"
    got="$(sha256sum < "$work/in" | cut -c1-64) $("$bin/prog_cosim_model" tests/fp_cosim/progs.txt "$name" < "$work/in" | sha256sum | cut -c1-64)"
    exp=$(awk -v f="$name" -v c="$c" '$1 == f && $2 == c { print $3, $4 }' tests/fp_cosim/prog_digests.txt)
    [ "$got" = "$exp" ] && echo "prog sample ok: $name chunk $c" || bad "prog $name chunk $c: model gives '$got', committed '$exp'"
  done
done < <(grep -v '^#' tests/fp_cosim/progs.txt | awk 'NF { print $1, $2 }')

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
"$bin/torchsum_model" --check --variant neon-wheel < "$work/sample.txt" > "$work/sample_got.txt"
cmp -s "$work/sample_got.txt" "$work/sample_exp.txt" \
  && echo "conformance sample ok: $(wc -l < "$work/sample.txt") cases" || bad "torchsum_model differs from committed output on the sample"

# T-10 cross-check: the compiled model reproduces the kernel-evaluated witnesses
# (TorchSum/Proofs/Witness.lean: w4_eval = 0x3F800003, w554_eval = 0x3F800122).
got=$(for n in 4 554; do python3 -c "print('W $n 3f800000' + ' 33800001' * ($n - 1))"; done \
  | "$bin/torchsum_model" --check --variant neon-wheel | tr '\n' ' ')
[ "$got" = "3f800003 3f800122 " ] && echo "compiled model = kernel-evaluated witnesses" \
  || bad "compiled torchsum_model gives '$got' on the Witness.lean inputs"

if (( fail )); then echo "model binding: FAIL"; exit 1; fi
echo "model binding: ok"
