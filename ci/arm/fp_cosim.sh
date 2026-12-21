#!/usr/bin/env bash
# Hardware side of the FP instruction cosim (tests/fp_cosim/README.md).
# Usage: ci/arm/fp_cosim.sh OUTDIR
# Builds tests/fp_cosim/gen.c and hw.c, runs every form on FP_COSIM_N cases (tests/fp_cosim/params.sh)
# in chunks, and compares sha256 of each chunk's case lines and hardware output lines with the
# committed model digests (tests/fp_cosim/digests.txt). Writes into OUTDIR/fp_cosim/:
#   summary.txt     host, FPCR/VL checks, per-form counts, timings, PASS/FAIL
#   chunks.txt      form chunk status in_sha hw_sha   (status: ok | GEN-DIFF | MISMATCH)
#   mismatch/       for up to 3 failing chunks per form: <form>.<chunk>.in.gz and .hw.gz
#                   (rerun the model locally: lake exe fp_cosim_model FORM < in, then diff)
# Exit status 0 iff every chunk matches.
# Local QEMU validation: CC=aarch64-linux-gnu-gcc CFLAGS_EXTRA=-static \
#   FP_COSIM_RUN="qemu-aarch64 -cpu max,sve128=on" ci/arm/fp_cosim.sh OUTDIR
set -euo pipefail
out="${1:?output dir}"
root=$(cd "$(dirname "$0")/../.." && pwd)
here="$root/tests/fp_cosim"
. "$here/params.sh"
dir="$out/fp_cosim"; mkdir -p "$dir/mismatch"
CC=${CC:-gcc}; CFLAGS_EXTRA=${CFLAGS_EXTRA:-}; RUN=${FP_COSIM_RUN:-}
jobs=${FP_COSIM_JOBS:-$(nproc)}
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
log() { echo "[$(date -u +%H:%M:%S)] $*" | tee -a "$dir/summary.txt"; }
: > "$dir/summary.txt"

log "host $(uname -m), $(nproc) cpus, runner prefix '${RUN}', cc $($CC --version | head -1)"
grep -m1 -i '^Features' /proc/cpuinfo >> "$dir/summary.txt" 2>/dev/null || true
$CC -O2 -Wall $CFLAGS_EXTRA -o "$work/gen" "$here/gen.c"
$CC -O2 -Wall -march=armv8-a+sve $CFLAGS_EXTRA -o "$work/hw" "$here/hw.c"
want_ver=$(sed -n 's/.*gen version \([0-9]*\),.*/\1/p' "$here/digests.txt")
have_ver=$($RUN "$work/gen" --version)
[ "$want_ver" = "$have_ver" ] || { log "FAIL: digests.txt is for gen version $want_ver, gen.c is $have_ver"; exit 1; }
# The corpus must be the one the digests describe: no environment override of N or of the forms.
want_n=$(sed -n 's/.*, \([0-9]*\) cases per form.*/\1/p' "$here/digests.txt")
want_forms=$(grep -v '^#' "$here/digests.txt" | awk '{print $1}' | uniq | tr '\n' ' ' | sed 's/ $//')
[ "$want_n" = "$FP_COSIM_N" ] || { log "FAIL: FP_COSIM_N=$FP_COSIM_N but digests.txt has $want_n cases per form"; exit 1; }
[ "$want_forms" = "$FP_COSIM_FORMS" ] || { log "FAIL: FP_COSIM_FORMS='$FP_COSIM_FORMS' but digests.txt has '$want_forms'"; exit 1; }
# hw.c itself refuses to run (exit 3/4) unless FPCR = 0 and the SVE VL can be set to 128 bits.
echo "00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 1111" \
  | $RUN "$work/hw" fadda_s > /dev/null || { log "FAIL: hw precondition (FPCR = 0, SVE VL = 128) not met"; exit 1; }
log "FPCR = 0 and SVE VL = 128 bits confirmed by hw"

one() {  # one FORM CHUNK
  local form=$1 c=$2 start=$(( $2 * FP_COSIM_CHUNK )) cnt=$FP_COSIM_CHUNK
  (( start + cnt > FP_COSIM_N )) && cnt=$(( FP_COSIM_N - start ))
  local f="$work/$form.$c"
  $RUN "$work/gen" "$form" "$FP_COSIM_SEED" "$start" "$cnt" > "$f.in"
  $RUN "$work/hw" "$form" < "$f.in" > "$f.hw" || echo "hw exit $?" >> "$f.hw"
  local ins hws exp st
  ins=$(sha256sum < "$f.in" | cut -c1-64); hws=$(sha256sum < "$f.hw" | cut -c1-64)
  exp=$(awk -v f="$form" -v c="$c" '$1 == f && $2 == c { print $3, $4 }' "$here/digests.txt")
  if [ "$exp" = "$ins $hws" ]; then st=ok; rm -f "$f.in" "$f.hw"
  elif [ "${exp%% *}" != "$ins" ]; then st=GEN-DIFF
  else st=MISMATCH; fi
  echo "$form $c $st $ins $hws" > "$f.res"
}
export -f one; export work here RUN FP_COSIM_SEED FP_COSIM_N FP_COSIM_CHUNK
nchunks=$(( (FP_COSIM_N + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK ))
fail=0; : > "$dir/chunks.txt"
for form in $FP_COSIM_FORMS; do
  t0=$(date +%s)
  for ((c = 0; c < nchunks; c++)); do echo "$form $c"; done | xargs -P "$jobs" -n 2 bash -c 'one "$0" "$1"'
  bad=0; dumped=0
  for ((c = 0; c < nchunks; c++)); do
    cat "$work/$form.$c.res" >> "$dir/chunks.txt"
    if ! grep -q " ok " "$work/$form.$c.res"; then
      bad=$((bad + 1))
      if (( dumped < 3 )); then
        gzip -nc "$work/$form.$c.in" > "$dir/mismatch/$form.$c.in.gz"
        gzip -nc "$work/$form.$c.hw" > "$dir/mismatch/$form.$c.hw.gz"
        dumped=$((dumped + 1))
      fi
    fi
  done
  (( bad > 0 )) && fail=1
  log "$form: $FP_COSIM_N cases ($($RUN "$work/gen" --ndirected "$form" 2>/dev/null || echo '?') directed), $nchunks chunks, $bad failing chunks, $(( $(date +%s) - t0 ))s"
done
if (( fail )); then log "RESULT: FAIL (see chunks.txt and mismatch/)"; exit 1; fi
log "RESULT: PASS, 0 mismatching chunks"
