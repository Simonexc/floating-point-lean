# Phase 0 report: reconnaissance and the decisive spike

Session 2026-12-20/21 on the x86 VM. Hardware evidence comes from the GitHub `ubuntu-24.04-arm` runner,
which is a **Neoverse-N2 or a Neoverse-V3** depending on the run (corrected in round 2: this line said
N2 for all runs). The CPU of each run is in `reports/phase1.md` §3. Detailed sub-reports are in `reports/phase0/`:
- `novelty.md`
- `wheel_recon.md`
- `binary_spikes.md`
- `l1_model.md`
- `hw/` (raw hardware results)

## Verdict: **GO**. Continued automatically to Phase 1, per tasks/PHASE0_1.md §4

| Go rule | Holds? | Evidence |
|---|---|---|
| G1: T1 for scalar `add` proved | yes | `FPLean.Spikes.Add.add_T1` (and also T1 for all `n` of the scalar `sum` loop) |
| G2: rounding bridge proved or bounded gap | yes, **fully proved** | `FPLean.Bridge.fadd32_R1_holds`, `…_relError_holds`, `…_special_holds`, … |
| G3: ≤ ~15 unsupported instruction forms, each modellable from ASL and cosimmable | yes, **2** (SVE128 variant) | vector `FADD .4S` (decoded, rejected by evaluator), SVE `FADDA` (not decoded) |
| G4: no stop rule fired | yes | S1–S5 checked below |

Stop rules:
- **S1** (prior work): did not fire. See `novelty.md`; the claim has to be narrowed (see the Novelty section).
- **S2** (AlphaProof cannot load or execute): did not fire. ProofLib loads `.o` bytes as code atoms, and both
  wheel functions are clean leaf functions.
- **S3** (unsupported FP semantics): did not fire. FPCR = 0 is confirmed on hardware before and after `torch.sum` (read from Python; see §7).
- **S4** (variant not extractable): did not fire. Both variants are found by symbol in `libtorch_cpu.so`.
- **S5** (scope change): did not fire. Everything stays inside OPERATING_PLAN §1. Scope note: the SVE128
  wheel variant needs a VL = 128 hypothesis; see below.

Every Lean statement is **PROPOSED (not approved)**. Proofs exist for all of them. No `sorry`,
`native_decide`, `bv_decide` or new axiom is used. The build-time axiom audit (`ci/AxiomAuditBuild.lean`,
allowlist `propext`, `Classical.choice`, `Quot.sound`) passes on every theorem in `FPLean.*`.

## 1. ISA model choice and gaps

**Choice: AlphaProof Code `arm64-semantics`** (pinned submodule `af5086e`, Lean 4.36), with
**ProofLib** as the proof infrastructure. ProofLib is now a path dependency, `prooflib-arm64`. It builds
in 10 min 20 s on the VM with a 5.6 GB peak.

Why:
- The scalar FP is bit-exact and follows ASL. It has already been cosimmed against our hardware for
  `FADD` s-form: 20,729 cases, 0 mismatches.
- It loads code from `.o` bytes.
- It has a usable AAPCS64 Hoare logic (`AbiCallOk`) with loops over a symbolic `n`.

LNSym and Kraken have no usable AArch64 FP, as found in the review rounds; this was re-confirmed in
`novelty.md`. lean-hardware-float is scalar-only, on Lean 4.38-rc2, and has no ℝ.

Gaps found:
- **Vector `FADD Vd.4S`** decodes, but the SIMD evaluator rejects it (`AsmCore/Pure/SimdOps.lean`
  414–426, 520–523). Both wheel variants use it 72 times.
- **SVE `FADDA Sd, Pg, Sd, Zm.S`** is not decoded (`SveDecode` has no FADDA). The SVE128 variant uses it
  once, in the scalar tail. GCC auto-vectorised that tail with a constant step of 4, so the code is
  correct only at VL = 128.
- Both forms are being added as a trusted extension in our own `lean/FPLean/Trusted/`, without
  editing vendor code. Each gets a TRUSTED.md entry and hardware cosim (Phase 1).
- FPCR is not part of AlphaProof's state; it is fixed to 0. That matches PyTorch's default (§7). FZ = 1
  would need a model extension and is out of scope.
- Infrastructure gaps:
  - `lake env lean` and a standalone `importModules` cannot import ProofLib-based modules, because
    `ProofLib.*` is split over two packages. The axiom audit therefore moved into a build-time module,
    `lake build AxiomAuditBuild`. It was checked to fail on an injected `sorry`.
  - ProofLib's symbolic stepper does not normalise negative immediate offsets under a symbolic base.
    The spike worked around it.
  - The V2/V5 decompiler workflows need Rust tools that are not built here.
- The SVE256 variant (Graviton3) is inlined into a larger callback and was not pursued.

## 2. IEEE / rounding approach

**Decision: our own lemmas over AlphaProof's definitions, with Mathlib.** No external FP library.
- **FloatLib** (Lean 4.37) does not build wholesale on 4.36: Batteries and Mathlib API drift. A subset
  does build with patching. Its `(n−1)·u·Σ|xᵢ|` sequential bound and its reduction-tree theorems were
  useful as blueprints, but were not needed.
- **lean-hardware-float** needs Lean 4.38-rc2, has no Mathlib and works over `Rat` only. It is a
  possible source of cross-check vectors.

Our real-number definitions are in `Bridge/SpecFAdd32.lean`:
- `toReal32`: the decode;
- `roundRNE32 r = roundEven(r / 2^e) · 2^e` with `e = max(⌊log₂|r|⌋ − 23, −149)`;
- `F32`: the set of finite binary32 values.

The definitions are deliberately simple, and three sanity theorems confirm them: nearest, ties-to-even,
and the overflow threshold `2^128 − 2^103`.

## 3. Which torch variant, instruction list and support status

Wheel: `torch-2.16.0+cpu-cp312-cp312-manylinux_2_28_aarch64.whl`
- sha256 `674cea89…dc03e`
- git `3136e671`, GCC 13.3
- `libtorch_cpu.so` sha256 `342e7ba0…57072`

Dispatch (`DispatchStub.cpp`):
- SVE + BF16 with VL 128 → **SVE128**: the GitHub ARM runners (Neoverse-N2 and Neoverse-V3), Graviton4 and Grace.
- VL 256 → SVE256: Graviton3.
- Anything else → DEFAULT.
- `ATEN_CPU_CAPABILITY=default` forces DEFAULT.

The hardware probe confirmed this (`reports/phase0/hw/dispatch_probe_run50697810823.json`):
- auto gives SVE128;
- `default` gives DEFAULT;
- `sve256` warns and falls back to DEFAULT;
- with 1 thread, results are bit-identical across all settings.

The kernel is `vectorized_inner_sum<float, …>`, a clean leaf function with no calls, PLT, GOT or
literal pools, reachable by symbol:
- DEFAULT: `0x4fc2720`, 354 instructions.
- SVE128: `0x33dc3b0`, 369 instructions.

SVE128 compiles the same NEON 4-lane `Vectorized<float>` source as DEFAULT (`ilp_factor` 8,
`tail_ilp_factor` 2). Its only SVE code is the auto-vectorised scalar tail.

| FP-relevant form | DEFAULT | SVE128 | AlphaProof |
|---|---:|---:|---|
| `fadd v.4s` | 72 | 72 | decoded, **rejected** |
| `fadda s, p, s, z.s` | – | 1 | **missing** |
| `fadd s` | 10 | 9 | supported (cosimmed) |
| `mov s, v.s[i]`, `whilelo`, `ld1w` (SVE), `ldp/ldur/stp q`, `movi`, `mov v.16b`, integer/branch/frame | yes | yes | "supported" = decodes and runs without exception on one test state. **Not semantically validated**, and ProofLib *stepper* support is unmeasured (cosim and stepper coverage are Phase 1 work; see §10) |

**Flagship variant: SVE128** (`0x33dc3b0`). It is what current Arm servers run by default, and it
needs only one more unsupported form than DEFAULT (`FADDA`, a sequential `FPAdd` fold from ASL,
cosimmable on the ARM runners).

Scope hypothesis: **VL = 128**, which dispatch guarantees for this variant.

Fallback: DEFAULT under `ATEN_CPU_CAPABILITY=default`. It shares the same L1 model and T2 bound, so
switching costs only the T1 proof.

## 4. Bridge spike result (0.3): fully proved

Against AlphaProof's unmodified `fpAdd fpFormat32 .RNE`. Proofs are in `lean/FPLean/Bridge/Proofs/FAdd32*.lean`
and `lean/FPLean/Lemmas/RoundEven.lean` / `RoundRNE32Props.lean`, 1,775 lines in total.

- **R1** (`fadd32_R1_holds`): for finite `a`, `b` with `|x+y| < 2^128 − 2^103`, the result is finite and
  `toReal32 r = roundRNE32 (x+y)`.
  - Overflow (`fadd32_overflow_holds`) gives ±∞ with OFC|IXC.
  - `fadd32_finiteIff_holds` says the result is finite iff there is no overflow.
- **R2** (`fadd32_relError_holds`): `r = (x+y)(1+δ)` with `|δ| ≤ 2^-24`, and **no absolute term**.
  Gradual underflow makes subnormal-range sums exact, and this is proved, not assumed.
- **R3** (`fadd32_special_holds`): bit-exact result and flags for:
  - sNaN quieting with IOC, and qNaN propagation with the first operand first;
  - ∞ + ∞, ∞ − ∞ (default NaN with IOC) and ∞ + finite;
  - signed zeros: (+0)+(−0) = +0 and (−0)+(−0) = −0;
  - x + ±0 = ±0 + x = x for finite nonzero x (for x = ±0 the signed-zero rule above applies; NaN
    and ∞ follow the NaN and ∞ rules).
- Non-vacuity: `fadd32_nonvacuous`, an inexact case that rounds up.
- Before any proof, the formulas were checked against `fpAdd` on 201,024 pairs
  (`tests/bridge/FAdd32RationalCheck.lean`, reproduced in 8.5 s). The ties-away mutant
  `FAdd32RationalCheckMutant.lean` is detected.
- Line count: 1,775 including the 157-line spec, or 1,618 for proofs and lemmas.
- Cost: about 0.5 h wall-clock, about 40 compile iterations and about 0.35 M tokens (including the
  library check). A clean rebuild takes 21.6 s with a 3.8 GB peak.
- Not stated: the IXC and UFC flags in the finite case, and the sign of an exact-zero result from
  `x + (−x)`. `toReal32` cannot see the sign; the bits are +0 under RNE.

## 5. Binary spikes with costs (0.4): all proved

Details are in `reports/phase0/binary_spikes.md`. All binaries are compiled with clang 18.1.3 for
`aarch64-linux-gnu`. Each `.o` is committed and byte-reproducible (`kernels/build.sh --check`).

| Spike | Instructions | Theorem | Wall | Attempts | Proof lines | Peak RSS |
|---|---:|---|---|---:|---:|---|
| (a) `float add(a,b)` -O2 | 2 | `Spikes.Add.add_T1` | ~3 min | 3 | 14 | 2.3 GB |
| (b) 1-accumulator `sum`, **all n**, -O2 | 7 | `Spikes.Sum.sum_T1` | ~5 min | 9 | 85 + 58 lemmas | 2.3 GB |
| (c1) repair: `unroll_count(2)` | 22 | `Spikes.SumUnroll2.sumUnroll2_T1` | ~4.5 min | ~18 | 198 | 2.4 GB |
| (c2) repair: `-mcpu=neoverse-n2` (4-way `ldp` + remainder loop) | 37 | `Spikes.SumN2.sumN2_T1` | ~6.7 min | ~16 | 281 | 2.4 GB |

What the statements mean (ProofLib `AbiCallOk`, AAPCS64):
- **Preconditions:** for every placement and every entry state with `x0 = x`, `x1 = n`, the buffer
  `ptsTo x dq (floatBytes xs)` (any read fraction), and no address wrap.
- **Termination and return:** execution terminates, returns to `x30`, and cannot exit or fault.
- **Preserved state:** callee-saved registers, SP and the caller stack are preserved, and the buffer is
  unchanged.
- **Result:** `V0 = zeroExtend (sumModel xs)` and `FPSR = fpsr ||| flags`, where `sumModel` is the left
  fold of `fpAdd` from +0.

Before any proof, all four were run under QEMU against the spec on 3,001 arrays, with result and FPSR
both matching.

Repair findings:
- `-O1`, `-O2`, `-O3`, `-Os` and `-funroll-loops` all produce **byte-identical** code for this source,
  so repair cost is zero.
- For a real schedule change (unroll, or the N2 tuning), the spec, the model and the memory/IEEE lemmas
  were reused unchanged.
- The proof script had to be rewritten: it came out 2–3.5× longer, with 40 to 73 lines reused verbatim.
- This is the first data point on the "cost of the second verification".

**Trust note:** the T1 statements depend on ProofLib definitions (`AbiCallOk`, `Reaches`, `ptsTo`,
`CodeAtomLoaded`) and on their adequacy with respect to AlphaProof's trusted `Step`. The ELF-symbol →
bytes link is checked by script (`tests/spikes/check_atoms.sh`), not by the kernel. Both points go into
TRUSTED.md in Phase 1, where the walking skeleton makes the dependency explicit.

## 6. L1 schedule model and conformance (0.5)

`lean/FPLean/Kernels/TorchSum/Schedule.lean` is an explicit `SumTree` over input indices, evaluated
only with `fpAdd fpFormat32 .RNE`. It mirrors `SumKernel.cpp` at `3136e671` function by function; the
order of additions is written out in `l1_model.md`:
- `row_sum` for n < 4;
- the cascade with `level_power`, block promotion and leftover rows;
- the two-vector tail, the accumulator fold, the scalar tail of 0–7 elements, and the horizontal lane
  adds;
- `+0 ⊕ f`.

The variant `neonWheel` adds the operand order that the disassembly shows: 7 commuted adds, which affect
only which NaN payload propagates.

**Conformance on real hardware** (`reports/phase0/hw/conformance/RESULT.md`):
- **0 mismatches in 1,045,293 cases** (1.42·10^8 elements), NaN payloads included.
- Runs: torch 2.16.0 on the ARM runner, single thread, both SVE128 (auto) and DEFAULT. The Phase 0
  run 50699988780 was on a **Neoverse-V3** (an earlier version said N2); the re-runs in Phase 1 are on
  N2 (run 50773983031) and V3 (run 50772885339).
- Lengths covered:
  - every n in 0..200 at high multiplicity (every `n mod 32` and `n mod 8`, and n < 4);
  - lengths up to 32,767;
  - ±65 around each cascade threshold `32·{16, 32, 256, 512, 4096, 8192, 12288}`;
  - the `level_power` change at 2^24+31 / 2^24+32.
- Values covered: special values (±0, subnormals, ±∞, NaN and sNaN with payloads, overflow, Astra's
  cancellation case).
- The case file's sha256 is identical on x86 and aarch64.
- The source-order variant `neon` differs from hardware in 123,701 cases, all with both results NaN:
  14,625 differ only in the NaN sign, 109,076 in the payload (55,413 of these also in the sign), none
  in the quiet bit and none involving a non-NaN (corrected 2026-12-21 after the Astra review; earlier text said 263). This confirms the operand
  swaps read from the disassembly.

Depth:
- The exact closed form is `max(s, t3+t+3) + 9` (`l1_model.md`).
- Astra's `3B + ⌊m/B³⌋ + 18` is a valid upper bound. It is within 2 of the running maxima of D, but
  loose for small n (66 against D(4) = 15: slack 51). Used as a budget it would impose a *stronger*
  admissibility hypothesis than `depthD` (corrected 2026-12-21; earlier text said "slack 2 at worst").
- The maximum depth is 35 for n ≤ 2^10, 95 for n ≤ 2^22 and 192 for n ≤ 2^26.
- Depth *drops* when `level_power` steps up: D(2^24+31) = 192, but D(2^24+32) = 125.
- Growth is O(n^¼), not logarithmic.

Dispatch facts that are read from source, not proved; they become TRUSTED.md entries:
- For a 1-D contiguous tensor with 1 thread, or with n < 32,768, `parallel_reduce` makes one serial
  `loop(…, n, 1)` call (`TensorIteratorReduce.cpp:29`).
- With the default thread count and n ≥ 32,768, the reduction is two-pass per thread. The hardware probe
  confirms that the result then differs (n = 200,003). **The headline claim is therefore single-thread.**

## 7. FZ policy

- `torch.set_flush_denormal` read-modify-writes FPCR.FZ on the calling thread only. It is off by default.
- In the wheel, `msr fpcr` appears only in `set_flush_denormal` and in pthreadpool's DISABLE_DENORMALS
  path, which is XNNPACK's and saves and restores FPCR.
- Hardware probe:
  - FPCR = 0 after `import torch`. It was read from Python before and after `torch.sum`, not inside the
    kernel. That is adequate for single-thread use: the only writers are `set_flush_denormal` and the
    XNNPACK path, which restores FPCR.
  - Subnormal sums survive by default.
  - After `set_flush_denormal(True)`, FPCR = 0x01000000 (FZ) and the subnormal sums flush to 0.
- **Policy: FPCR = 0 (FZ = 0) is a scope hypothesis.** It matches AlphaProof's fixed FPCR. FZ = 1 is out
  of scope and is documented as such.

## 8. Novelty

Details are in `reports/phase0/novelty.md`. **S1 does not fire**, but PLAN §1's "nobody has published
this combination" is too broad. The nearest prior work:
- **RealCake** (ECOOP 2022): T1+T2 down to machine code, but only through its own verified compiler and
  only for straight-line FPBench kernels.
- **TensorLean** (arXiv 2612.05654, Nov 2026): round-off bounds for production GPU kernels at the PTX
  level, with `ptxas` and SMT solvers trusted and no bit-exact layer. Needs a re-check before any paper.
- **Harrison's** IA-64 work: hand-written sequences.

Defensible claim: the first kernel-checked proof that an **unmodified shipped binary from a
conventional optimising compiler** (the AArch64 `vectorized_inner_sum` in a pinned PyTorch wheel)
meets a real-number accuracy contract **for all n**. It composes a bit-exact T1 for the NEON loop with
the tails and a depth-D(n) = O(n^¼) T2, together with measured re-proof costs. Each qualifier is
load-bearing. Scoop risk in the Lean ecosystem is high: the scalar ingredients are all public, and the
missing piece is vector FP semantics.

## 9. Revised estimates

The Phase 0 spikes went much faster than planned: about one day, against two weeks. But the spike
binaries are 2–37 instructions, while the flagship function is 354–369 instructions, with a 4-level
cascade whose block size is set at run time. Revised estimates, all low-to-medium confidence:

| Phase (OPERATING_PLAN §4) | Plan | Revised | Main risk |
|---|---|---|---|
| 1. Bridge, vector `FADD`/`FADDA` extension, cosim, generic T2, walking skeleton | weeks 3–6 | **1–2 weeks** (scalar bridge and generic T2 already done) | extension trust and plumbing it into ProofLib's stepper |
| Scalar and multi-accumulator loops, cascade coverage and depth invariant | weeks 7–10 | 2–4 weeks | the cascade invariant (`i & mask` promotion over symbolic m) |
| NEON cascade with tails; T1 for the wheel's `vectorized_inner_sum` | weeks 11–15 | 3–6 weeks | symbolic execution of 369 instructions with 8 vector accumulators, and ProofLib stepper limits (negative offsets, 128-bit lanes) |
| PDD experiments (commit replay 5ee61255, compiler change, wrong change) | weeks 16–18 | 3 weeks (unchanged; protected) | repair cost on the big function |
| Evaluation, write-up | weeks 19–22 | 3–4 weeks | — |

## 10. Fable review and response

The full review is in `reports/reviews/2026-12-21-fable-phase0.md`. Its verdict: GO is justified by the
letter of G1–G4, and the statements are sound with no vacuity. But the decisive flagship risk was not
spiked, so the Phase 0 cost data does not transfer to the flagship, and the §9 estimates for the
369-instruction T1 are **not evidence-based**. I accept that.

Main points and what was done (in Phase 1; see `reports/phase1.md`):

| # | Point (severity) | Action |
|---|---|---|
| 1 | **critical.** No T1 over code containing `fadd v.4s`. The trusted extension `StepExt` is a separate relation, so ProofLib's `Reaches`/`AbiCallOk`/`sym_*` do not apply to it | Phase 1 spike: all-n T1 of a NEON 4-lane sum binary under `StepExt`, comparing the routes segment-and-glue, ProofLib-generic-over-`StepExt` and vendor patch (owner decision) |
| 2 | **major.** The Phase 0 T1 meaning rests on ProofLib's untrusted `AbiCallOk`/`Reaches` | Walking skeleton restated over AlphaProof's trusted `Specs.Dsl.subroutine_ok` (`StepReaches`) via ProofLib adequacy; `Specs.Dsl` added to TRUSTED.md |
| 3 | **major.** "Supported" ≠ validated; stepper coverage unmeasured | Cosim extended to all data-path forms of the flagship (`mov s,v.s[i]`, Q loads/stores, `whilelo`+NZCV, predicated `ld1w`, `movi`, `mov v.16b`) |
| 4 | **major.** Missing trust rows: bytes link, dispatch facts, VL = 128 | TRUSTED.md rows added in Phase 1 |
| 5 | **major.** The contract must match the real function boundary: n ≥ 4, `*out` read and written, `size1`, FPSR policy | Folded into the proposed flagship contract |
| 6 | **major.** L1 structural lemmas (leaf permutation, depth bound) are unproved | Phase 1 item 5 |
| 7 | minor. Line counts, swap count, unbacked 201,024 claim, `Schedule.lean` header, FPCR wording, `level_power = 5` thin | Fixed in this report and the sub-reports. The check script is committed (`tests/bridge/`). More conformance cases around 2^24 are queued |
