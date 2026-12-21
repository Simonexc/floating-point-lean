# spike_sum

`sum.c`: `float sum(const float *x, size_t n) { float s = 0.0f; for (size_t i = 0; i < n; i++) s += x[i]; return s; }`

- Compiler: Ubuntu clang version 18.1.3 (1ubuntu1) (`clang-18 1:18.1.3-1ubuntu1`), x86-64 Ubuntu 24.04.
- Command (from `kernels/build.sh`): `clang -O2 -fno-vectorize -fno-slp-vectorize --target=aarch64-linux-gnu -c sum.c -o sum.o`
- Result: a 1-accumulator, **not unrolled** loop (clang 18 does not unroll it at -O2 for the generic
  target), so no `-fno-unroll-loops` was needed. `-O1`, `-O3`, `-Os` and `-O2 -funroll-loops` give
  byte-identical code (checked; `build.sh` re-checks `-O1`). With `-mcpu=neoverse-n2` clang does
  unroll by 4: see `../spike_sum_n2`.
- Disassembly: `sum.o.dis` (`llvm-objdump -d -r`, LLVM 18.1.3).
- `sum.o` sha256 `3baaf9f277c396cb2ecf3a885ae7a8d2f2d90ef18401d71f28d3bf9df80d09ea`; `.text` at 0x40, 28 bytes; symbol `sum` = `.text+0`, size 28.
- Lean: `FPLean.Spikes.Sum.sumAtom`, statement `SumT1`, proof `sum_T1`.
