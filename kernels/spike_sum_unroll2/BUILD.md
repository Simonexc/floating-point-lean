# spike_sum_unroll2 (proof-repair variant 1)

`sum_unroll2.c` = `../spike_sum/sum.c` plus `#pragma clang loop unroll_count(2)` on the loop.

- Compiler and flags as `spike_sum`: `clang -O2 -fno-vectorize -fno-slp-vectorize --target=aarch64-linux-gnu -c sum_unroll2.c -o sum_unroll2.o`
- Result: 2-way unrolled main loop (`ldp s1, s2`, two sequential `fadd`), `and x9, x1, #~1` trip
  count, `tbz` odd tail. Order of additions is still sequential.
- `sum_unroll2.o` sha256 `0a07af699d2e5eb5b1e97990dd8c39eeeaa6d06baae463d145dfff4a0515b9b1`; `.text` at 0x40, 88 bytes.
- Lean: `FPLean.Spikes.SumUnroll2.sumUnroll2Atom`, statement `SumUnroll2T1` (same `sumSpec`),
  proof `sumUnroll2_T1`.
