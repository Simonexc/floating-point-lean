#!/usr/bin/env bash
# Hardware side of the program (data-path) cosim (tests/fp_cosim/README.md, "Program cosim").
# Usage: ci/arm/prog_cosim.sh OUTDIR
# Builds tests/fp_cosim/pgen.c and phw.c, runs every program of tests/fp_cosim/progs.txt on its case
# count in chunks, and compares sha256 of each chunk's case lines and hardware output lines with the
# committed model digests (tests/fp_cosim/prog_digests.txt). Writes into OUTDIR/prog_cosim/:
#   summary.txt, chunks.txt (name chunk status in_sha hw_sha; status ok | GEN-DIFF | MISMATCH),
#   mismatch/<name>.<chunk>.{in,hw}.gz for up to 3 failing chunks per program
#   (rerun the model locally: lake exe prog_cosim_model tests/fp_cosim/progs.txt NAME < in).
# Exit status 0 iff every chunk matches.
# Local QEMU validation: CC=aarch64-linux-gnu-gcc CFLAGS_EXTRA=-static \
#   FP_COSIM_RUN="qemu-aarch64 -cpu max,sve128=on" ci/arm/prog_cosim.sh OUTDIR
set -euo pipefail
out="${1:?output dir}"
root=$(cd "$(dirname "$0")/../.." && pwd)
here="$root/tests/fp_cosim"
. "$here/params.sh"
dir="$out/prog_cosim"; mkdir -p "$dir/mismatch"
CC=${CC:-gcc}; CFLAGS_EXTRA=${CFLAGS_EXTRA:-}; RUN=${FP_COSIM_RUN:-}
jobs=${FP_COSIM_JOBS:-$(nproc)}
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
log() { echo "[$(date -u +%H:%M:%S)] $*" | tee -a "$dir/summary.txt"; }
: > "$dir/summary.txt"

log "host $(uname -m), $(nproc) cpus, runner prefix '${RUN}', cc $($CC --version | head -1)"
$CC -O2 -Wall $CFLAGS_EXTRA -o "$work/pgen" "$here/pgen.c"
$CC -O2 -Wall -march=armv8-a+sve $CFLAGS_EXTRA -o "$work/phw" "$here/phw.c"
want=$(sed -n 's/.*pgen version \([0-9]*\),.*progs.txt sha256 \([0-9a-f]*\)\..*/\1 \2/p' "$here/prog_digests.txt")
have="$($RUN "$work/pgen" --version) $(sha256sum < "$here/progs.txt" | cut -c1-64)"
[ "$want" = "$have" ] || { log "FAIL: prog_digests.txt is for '$want', have '$have'"; exit 1; }
$RUN "$work/phw" "$here/progs.txt" dup < /dev/null \
  || { log "FAIL: phw precondition (FPCR = 0, SVE VL = 128) not met"; exit 1; }
log "FPCR = 0 and SVE VL = 128 bits confirmed by phw"

one() {  # one NAME CHUNK N
  local name=$1 c=$2 n=$3 start=$(( $2 * FP_COSIM_CHUNK )) cnt=$FP_COSIM_CHUNK
  (( start + cnt > n )) && cnt=$(( n - start ))
  local f="$work/$name.$c" ins hws exp st
  $RUN "$work/pgen" "$name" "$FP_COSIM_SEED" "$start" "$cnt" > "$f.in"
  $RUN "$work/phw" "$here/progs.txt" "$name" < "$f.in" > "$f.hw" || echo "phw exit $?" >> "$f.hw"
  ins=$(sha256sum < "$f.in" | cut -c1-64); hws=$(sha256sum < "$f.hw" | cut -c1-64)
  exp=$(awk -v f="$name" -v c="$c" '$1 == f && $2 == c { print $3, $4 }' "$here/prog_digests.txt")
  if [ "$exp" = "$ins $hws" ]; then st=ok; rm -f "$f.in" "$f.hw"
  elif [ "${exp%% *}" != "$ins" ]; then st=GEN-DIFF
  else st=MISMATCH; fi
  echo "$name $c $st $ins $hws" > "$f.res"
}
export -f one; export work here RUN FP_COSIM_SEED FP_COSIM_CHUNK
fail=0; : > "$dir/chunks.txt"
while read -r name n; do
  t0=$(date +%s); nch=$(( (n + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK ))
  for ((c = 0; c < nch; c++)); do echo "$name $c $n"; done | xargs -P "$jobs" -n 3 bash -c 'one "$0" "$1" "$2"'
  bad=0; dumped=0
  for ((c = 0; c < nch; c++)); do
    cat "$work/$name.$c.res" >> "$dir/chunks.txt"
    if ! grep -q " ok " "$work/$name.$c.res"; then
      bad=$((bad + 1))
      if (( dumped < 3 )); then
        gzip -nc "$work/$name.$c.in" > "$dir/mismatch/$name.$c.in.gz"
        gzip -nc "$work/$name.$c.hw" > "$dir/mismatch/$name.$c.hw.gz"
        dumped=$((dumped + 1))
      fi
    fi
  done
  if (( bad > 0 )); then fail=1; fi
  log "$name: $n cases, $nch chunks, $bad failing chunks, $(( $(date +%s) - t0 ))s"
done < <(grep -v '^#' "$here/progs.txt" | awk 'NF { print $1, $2 }')
if (( fail )); then log "RESULT: FAIL (see chunks.txt and mismatch/)"; exit 1; fi
log "RESULT: PASS, 0 mismatching chunks"
