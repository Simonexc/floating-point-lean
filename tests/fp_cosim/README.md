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
    normal, ±1, ties at 1 + 2^-24 and 2^24 + 1, odd/even significands, ±max finite, the overflow tie
    edge 2^104, ±inf, qNaN/sNaN with distinct payloads). `fadd_4s` places every pair in every lane;
    `fadda_s` crosses accumulator × element pairs with 12 predicate patterns (all-true, all-false,
    whilelo prefixes, sparse, non-element bits set).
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
