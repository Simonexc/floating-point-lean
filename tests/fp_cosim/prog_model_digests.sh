#!/usr/bin/env bash
# Model side of the program (data-path) cosim: regenerate tests/fp_cosim/prog_digests.txt (any host).
# For every program in progs.txt and every chunk of FP_COSIM_CHUNK cases: sha256 of the case lines
# (pgen.c) and of the model's output lines (lake exe prog_cosim_model).
# Usage: tests/fp_cosim/prog_model_digests.sh [JOBS]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd)
. "$here/params.sh"
jobs=${1:-$(nproc)}
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cc -O2 -Wall -o "$work/pgen" "$here/pgen.c"
(cd "$root" && lake build prog_cosim_model >/dev/null)
model="$root/.lake/build/bin/prog_cosim_model"
one() {  # one NAME CHUNK N
  local name=$1 c=$2 n=$3 start=$(( $2 * FP_COSIM_CHUNK )) cnt=$FP_COSIM_CHUNK
  (( start + cnt > n )) && cnt=$(( n - start ))
  local f="$work/$name.$c"
  "$work/pgen" "$name" "$FP_COSIM_SEED" "$start" "$cnt" > "$f.in"
  "$model" "$here/progs.txt" "$name" < "$f.in" > "$f.out"
  [ "$(wc -l < "$f.out")" -eq "$cnt" ] || { echo "model failed on $name chunk $c" >&2; exit 1; }
  echo "$name $c $(sha256sum < "$f.in" | cut -c1-64) $(sha256sum < "$f.out" | cut -c1-64)" > "$f.dig"
  rm -f "$f.in" "$f.out"
}
export -f one; export work model here FP_COSIM_SEED FP_COSIM_CHUNK
progs=$(grep -v '^#' "$here/progs.txt" | awk 'NF { print $1, $2 }')
t0=$(date +%s)
echo "$progs" | while read -r name n; do
  for ((c = 0; c < (n + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK; c++)); do echo "$name $c $n"; done
done | xargs -P "$jobs" -n 3 bash -c 'one "$0" "$1" "$2"'
{
  echo "# Program cosim digests (tests/fp_cosim/README.md). pgen version $("$work/pgen" --version)," \
       "seed $FP_COSIM_SEED, chunk $FP_COSIM_CHUNK, progs.txt sha256 $(sha256sum < "$here/progs.txt" | cut -c1-64)."
  echo "# model-hash $(python3 "$root/ci/model_hash.py" ProgCosim tests/fp_cosim/progs.txt) (ci/model_hash.py ProgCosim tests/fp_cosim/progs.txt)"
  echo "# name chunk sha256(case lines) sha256(model output lines)"
  echo "$progs" | while read -r name n; do
    for ((c = 0; c < (n + FP_COSIM_CHUNK - 1) / FP_COSIM_CHUNK; c++)); do cat "$work/$name.$c.dig"; done
  done
} > "$here/prog_digests.txt"
echo "program model digests: $(grep -vc '^#' "$here/prog_digests.txt") chunks in $(( $(date +%s) - t0 ))s with $jobs jobs"
