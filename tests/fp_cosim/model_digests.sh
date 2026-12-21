#!/usr/bin/env bash
# Model side of the FP instruction cosim: regenerate tests/fp_cosim/digests.txt on any host (x86 is
# fine). For every form and chunk of FP_COSIM_CHUNK cases it records sha256 of the case lines (from
# gen.c) and sha256 of the model's output lines (lake exe fp_cosim_model, i.e. FPLean.Trusted's
# StepExt semantics: our extension plus AlphaProof's decode/execInstPure).
# Usage: tests/fp_cosim/model_digests.sh [JOBS]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd)
. "$here/params.sh"
jobs=${1:-$(nproc)}
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cc -O2 -Wall -o "$work/gen" "$here/gen.c"
(cd "$root" && lake build fp_cosim_model >/dev/null)
model="$root/.lake/build/bin/fp_cosim_model"
nchunks=$(( (FP_COSIM_N + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK ))
one() {  # one FORM CHUNK
  local form=$1 c=$2 start=$(( $2 * FP_COSIM_CHUNK )) cnt=$FP_COSIM_CHUNK
  (( start + cnt > FP_COSIM_N )) && cnt=$(( FP_COSIM_N - start ))
  local f="$work/$form.$c"
  "$work/gen" "$form" "$FP_COSIM_SEED" "$start" "$cnt" > "$f.in"
  "$model" "$form" < "$f.in" > "$f.out"
  [ "$(wc -l < "$f.out")" -eq "$cnt" ] || { echo "model failed on $form chunk $c" >&2; exit 1; }
  grep -q model-fault "$f.out" && { echo "model fault in $form chunk $c" >&2; exit 1; }
  echo "$form $c $(sha256sum < "$f.in" | cut -c1-64) $(sha256sum < "$f.out" | cut -c1-64)" > "$f.dig"
  rm -f "$f.in" "$f.out"
}
export -f one; export work model FP_COSIM_SEED FP_COSIM_N FP_COSIM_CHUNK
t0=$(date +%s)
for form in $FP_COSIM_FORMS; do for ((c = 0; c < nchunks; c++)); do echo "$form $c"; done; done \
  | xargs -P "$jobs" -n 2 bash -c 'one "$0" "$1"'
{
  echo "# FP instruction cosim digests (tests/fp_cosim/README.md). gen version $("$work/gen" --version)," \
       "seed $FP_COSIM_SEED, $FP_COSIM_N cases per form, chunk $FP_COSIM_CHUNK."
  echo "# model-hash $(python3 "$root/ci/model_hash.py" CosimExt) (ci/model_hash.py CosimExt)"
  echo "# form chunk sha256(case lines) sha256(model output lines)"
  for form in $FP_COSIM_FORMS; do for ((c = 0; c < nchunks; c++)); do cat "$work/$form.$c.dig"; done; done
} > "$here/digests.txt"
echo "model digests: $(grep -vc '^#' "$here/digests.txt") chunks in $(( $(date +%s) - t0 ))s with $jobs jobs"
