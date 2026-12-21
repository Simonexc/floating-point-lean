#!/bin/sh
# Build a host executable from the *source text* of SumKernel.cpp's float32 inner-sum path.
# Usage: build.sh SumKernel.cpp OUTDIR
# Extracts the policies, store, multi_row_sum, row_sum, vectorized_inner_sum, scalar_inner_sum and
# scalar_outer_sum verbatim (line ranges
# below are for commit 3136e671), replacing only `defined(__aarch64__)` by `AARCH64_SCHEDULE` so the
# aarch64 constants (ilp_factor 8, tail_ilp_factor 2) can be compiled on x86. Builds two binaries:
# neon (LANES=4, AARCH64_SCHEDULE=1) and avx2 (LANES=8, AARCH64_SCHEDULE=0).
set -eu
src=$1; out=$2; here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
{
  echo '#include "shim.h"'
  echo 'namespace at::native {'
  sed -n '42,64p;71,86p;88,90p;111,114p;309,339p;374,530p;575,595p' "$src" | sed 's/defined(__aarch64__)/AARCH64_SCHEDULE/'
  echo '}'
  cat "$here/driver.inc"
} > "$out/sumkernel_excerpt.cpp"
for v in neon:4:1 avx2:8:0; do
  name=${v%%:*}; rest=${v#*:}; lanes=${rest%%:*}; a64=${rest#*:}
  g++ -std=c++20 -O2 -ffp-contract=off -fno-fast-math -I"$here" -DLANES=$lanes -DAARCH64_SCHEDULE=$a64 \
    -o "$out/src_sum_$name" "$out/sumkernel_excerpt.cpp"
done
