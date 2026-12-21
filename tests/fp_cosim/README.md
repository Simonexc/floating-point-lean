# FP instruction cosim: model versus real AArch64 hardware

Two harnesses live here.

1. **Scalar `FADD` binary32** (original, `fadd32.c`, `CosimModel.lean`, `cases_fadd32.txt`,
   `expected_fadd32.txt`): run by the `arm-cosim` CI job directly.
2. **Generalised instruction cosim** (`gen.c`, `hw.c`, `CosimExt.lean`, `params.sh`,
   `model_digests.sh`, `digests.txt`, hardware driver `ci/arm/fp_cosim.sh`). Forms:

   | form | instruction (word) | model |
   |---|---|---|
   | `fadd_s` | `fadd s0, s1, s2` (`0x1e222820`) | AlphaProof `decode`/`execInstPure` |
   | `fadd_4s` | `fadd v0.4s, v1.4s, v2.4s` (`0x4e22d420`) | `FPLean.Trusted` extension |
   | `fadda_s` | `fadda s0, p1, s0, z1.s` (`0x65982420`), SVE VL = 128 | `FPLean.Trusted` extension |
   | `faddp_s` | `faddp s0, v1.2s` (`0x7e30d820`) | AlphaProof `decode`/`execInstPure` |

## How it works

- `gen.c FORM SEED START COUNT` prints case lines `V0 V1 V2` (four 32-bit words each, word k = lane
  k) and `P1` (16 bits). Integer-only portable C: identical bytes on x86-64 and AArch64 (gcc, clang;
  argument evaluation order is sequenced explicitly). Each case is a pure function of
  `(FORM, SEED, i)`.
  - Directed cases first: all ordered pairs of 50 special values (±0, ±min/max subnormal, ±min
    normal, ±1, ties at 1 + 2^-24 and 2^24 + 1, odd/even significands, ±max finite, ±2^104 (one ulp of
    max finite; the exact overflow tie max + 2^103 is not among them), ±inf, qNaN/sNaN with distinct payloads). `fadd_4s` places every pair in every lane;
    `fadda_s` crosses accumulator × element pairs with 12 predicate patterns (all-true, all-false,
    whilelo prefixes, sparse, non-element bits set); since gen version 2 the element is placed in the
    pattern's first active lane, so each pair is the first addition FADDA performs for the 10 patterns
    with an active lane (for the 2 with none, `0x0000` and `0xeeee`, 5,000 cases, FADDA performs no
    addition and returns the accumulator) (version 1 placed it
    in lane `(q + t) mod 4`, which could be inactive or preceded by other active lanes).
  - Then seeded random (splitmix64): uniform bits, special values, subnormal and near-overflow
    exponents, close exponents (cancellation), half-ulp offsets (ties), short significands; random
    predicates (arbitrary bits, whilelo prefixes, all-true, all-false) for `fadda_s`.
  - Every word not used as an operand is random, so destination zero-extension and ignored lanes are
    checked too.
- `hw.c FORM` (AArch64 + SVE) loads V0, V1, V2, P1, clears FPSR, executes the one instruction and
  prints the full V0 and FPSR. It refuses to run unless FPCR = 0 and the SVE VL can be set to 128.
- `CosimExt.lean` (`lake exe fp_cosim_model FORM`) does the same on the Lean model, dispatching
  exactly as `FPLean.Trusted.StepExt` (extension first, otherwise AlphaProof).
- Per chunk of 10^5 cases, sha256 of the case lines and of the output lines. `digests.txt`
  (committed) holds the model's digests; `ci/arm/fp_cosim.sh` recomputes both on hardware and
  compares. A case-digest difference (`GEN-DIFF`) means the generator diverged; an output-digest
  difference (`MISMATCH`) is a model/hardware disagreement. Failing chunks (up to 3 per form) are
  saved gzipped; rerun the model locally on the `.in` file and diff against `.hw`.

## Commands

```sh
tests/fp_cosim/model_digests.sh            # model side, regenerates digests.txt (~30 s on 48 cores)
ci/arm/fp_cosim.sh OUTDIR                  # hardware side (AArch64 + SVE)
# local QEMU dry run (not a hardware oracle):
CC=aarch64-linux-gnu-gcc CFLAGS_EXTRA=-static FP_COSIM_RUN="qemu-aarch64 -cpu max,sve128=on" \
  ci/arm/fp_cosim.sh OUTDIR
```

Changing `gen.c`, `params.sh`, the model or AlphaProof's pin requires regenerating `digests.txt`
(bump `GEN_VERSION` in `gen.c` when the case stream changes).

Note: `UFC` never appears for addition with `FZ = 0` (a tiny sum of binary32 values is exact), so
the underflow flag is only checked negatively.

## Program cosim (data-path forms of the flagship kernel)

Files: `progs.txt` (single source of the programs: name, case count, pointer registers, instruction
words), `pgen.c` (generator; includes `gen.c` for its FP value classes), `phw.c` (hardware),
`ProgCosim.lean` (`lake exe prog_cosim_model PROGS_TXT NAME`), `prog_model_digests.sh`,
`prog_digests.txt`, and the hardware driver `ci/arm/prog_cosim.sh OUTDIR`.

Each program is a short sequence of instruction words, taken verbatim from `vis_float_SVE128` /
`vis_float_DEFAULT` where the form occurs there:

| program | forms | cases |
|---|---|---|
| `dup` | `mov s, v.s[i]`, i = 0..3, incl. `mov s0, v0.s[3]` | 10^7 |
| `ldpq` | `ldp q, q, [x]`, `ldp q, q, [x, #0x40]` | 10^7 |
| `ldurq` | `ldur q, [x, #-0x60/-0x50/-0x20/-0x10]` | 10^7 |
| `ldrq` | `ldr q, [x]`, `ldr q, [x, #0x10]` | 10^7 |
| `spq` | `stp q, q, [sp, #imm]`, `ldp q, q, [sp, #imm]` | 10^7 |
| `scal` | `ldr s, [x], #4` (post-index), `ldr s, [x]`, `str s, [x]`, `stp q, q, [x, #0x10]` | 10^7 |
| `movi` | `mov v.16b, v.16b` (ORR), `movi v.2s/4s/2d, #0` | 10^7 |
| `wl` | `whilelo p0.s, x0, x5` (P0 and NZCV) | 10^7 |
| `wlz` | `whilelo p0.s, xzr, x5` | 10^7 |
| `ptrue` | `ptrue p0.s`, `ptrue p1.b, vl32` | 10^7 |
| `ld1w` | `ld1w {z3.s}, p0/z, [x6, x0, lsl #2]` | 10^7 |
| `tail` | the SVE128 tail loop `mov x0,#0; whilelo; nop; L: ld1w; add; fadda; whilelo; b.ne L` | 10^7 |
| `spdx` | `stp d, d, [sp, #imm]`, `ldp d, d, [sp, #imm]`, `str x, [sp, #imm]`, `ldr x, [sp, #imm]` (the forms of the binary's d8–d15 saves and x spills, on d0–d3 and x1–x2; from GNU as) | 10^7 |
| `intops` | `csel x, x, x, lt`, `asr x, x, #imm`, `sbfx x, x, #2, #30`, `clz x, x`, `tst x, x` (the binary's entry-code integer forms, on x0–x7; from GNU as) | 10^7 |

The state compared after the program: V0..V3 (full 128 bits), X0..X7, SP (for `spq`, `spdx`), P0, P1, NZCV,
FPSR and the whole 128-byte buffer; or `fault`. The buffer ends exactly at a `PROT_NONE` guard page
on hardware, and nothing else is mapped in the model, so loads whose inactive SVE lanes (or the
unused tail of the last vector) lie beyond the buffer are checked not to fault, and loads of active
lanes beyond it must fault on both sides. Inputs: random register contents and FP-class buffer
words; pointer registers get (mostly 4-aligned) in-range offsets; `whilelo` operands from a set of
64-bit edge values (0..9, 2^31, 2^32, 2^63 ± 2, 2^64 − 6..2^64 − 1) — all pairs directed, then
near-equal and random; `ld1w`: all 16 element masks at all 33 offsets, then tail-length prefixes,
arbitrary predicate bits and index wrap-around (`x0 = 2^62 − m + i`); `tail`: every n = 0..32 with
the data ending at the guard page or not, special values, then random FP chains. Note that `tail`
takes n (x5) and the data pointer (x6) as **inputs**: the instructions that compute them in the
binary are not part of the program, and only the directed half and about half of the random cases
place the data at the guard page.

```sh
tests/fp_cosim/prog_model_digests.sh       # model side (~5 min on 48 cores)
ci/arm/prog_cosim.sh OUTDIR                # hardware side
CC=aarch64-linux-gnu-gcc CFLAGS_EXTRA=-static FP_COSIM_RUN="qemu-aarch64 -cpu max,sve128=on" \
  ci/arm/prog_cosim.sh OUTDIR              # local QEMU dry run
```
Changing `progs.txt` or `pgen.c` requires regenerating `prog_digests.txt` (the driver checks the
`progs.txt` hash and `PGEN_VERSION`).
