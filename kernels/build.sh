#!/usr/bin/env bash
# Rebuild the spike kernels and their disassembly. Deterministic for a fixed clang version
# (recorded in BUILD.md). Usage: kernels/build.sh [--check]  (--check: fail if outputs change).
set -euo pipefail
cd "$(dirname "$0")"
CLANG=${CLANG:-clang}
TGT=--target=aarch64-linux-gnu
build() { # dir src obj flags...
  local d=$1 src=$2 obj=$3; shift 3
  (cd "$d" && "$CLANG" "$@" $TGT -c "$src" -o "$obj.new" \
     && llvm-objdump -d -r "$obj.new" | sed "s/$obj.new/$obj/" > "$obj.dis.new")
  for f in "$obj" "$obj.dis"; do
    if [[ "${CHECK:-0}" == 1 ]]; then cmp "$d/$f" "$d/$f.new"; rm "$d/$f.new"; else mv "$d/$f.new" "$d/$f"; fi
  done
}
[[ "${1:-}" == --check ]] && CHECK=1
build spike_add add.c add.o -O2
build spike_sum sum.c sum.o -O2 -fno-vectorize -fno-slp-vectorize
build spike_sum_unroll2 sum_unroll2.c sum_unroll2.o -O2 -fno-vectorize -fno-slp-vectorize
build spike_sum_n2 sum.c sum_n2.o -O2 -fno-vectorize -fno-slp-vectorize -mcpu=neoverse-n2
build spike_vsum vsum.c vsum.o -O2   # NEON intrinsics; loop has fadd v0.4s (StepExt)
# -O1 gives byte-identical code for sum.c (recorded, not committed as a separate object):
"$CLANG" -O1 -fno-vectorize -fno-slp-vectorize $TGT -c spike_sum/sum.c -o /dev/stdout 2>/dev/null \
  | cmp - spike_sum/sum.o >/dev/null && echo "sum.c: -O1 object identical to -O2" || echo "sum.c: -O1 differs from -O2"
