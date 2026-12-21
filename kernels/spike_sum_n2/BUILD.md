# spike_sum_n2 (proof-repair variant 2)

`sum.c` is a verbatim copy of `../spike_sum/sum.c`; only a flag changes: `-mcpu=neoverse-n2`
(the core of the ARM CI runner).

- Command: `clang -O2 -fno-vectorize -fno-slp-vectorize -mcpu=neoverse-n2 --target=aarch64-linux-gnu -c sum.c -o sum_n2.o`
- Result: 4-way unrolled main loop (two `ldp s1, s2` per iteration, one with a negative offset
  `[x11, #-8]`, negative counter `x9`), `nop` alignment padding, and a 1-element remainder loop.
  Order of additions is still sequential.
- `sum_n2.o` sha256 `bececa577724a438d31487909228a7ab762bfed106ee4d2522748c27eebdf9e6`; `.text` at 0x40, 148 bytes.
- Lean: `FPLean.Spikes.SumN2.sumN2Atom`, statement `SumN2T1` (same `sumSpec`), proof `sumN2_T1`.
