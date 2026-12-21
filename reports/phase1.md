# Phase 1 report: bridge and walking skeleton (Checkpoint 1)

Session 2026-12-21 on the x86 VM. Hardware evidence comes from the GitHub ARM runner (Neoverse-N2,
SVE VL = 128). This continues automatically from the Phase 0 GO (`reports/phase0.md`).

Sub-reports:
- `reports/phase1/contract.md`
- `reports/phase1/vsum_spike.md`
- `tests/mutation/README.md`
- `lean/FPLean/Trusted/README.md`
- `tests/fp_cosim/README.md`

**Every statement is PROPOSED (not approved)**, and every one listed here is proved. There is no
`sorry`, `native_decide`, `bv_decide`, `implemented_by`, `extern` or new axiom. The build-time axiom
audit (`lake build AxiomAuditBuild`, allowlist `propext`, `Classical.choice`, `Quot.sound`) checks all
510 theorems in `FPLean.*` with 0 violations. A full `lake build` of the project takes about 6 s
incrementally; the clean ProofLib build is about 10 min with a 5.6 GB peak.

## 1. Results

| Item (tasks/PHASE0_1.md §5) | Result | Key theorems / evidence |
|---|---|---|
| 1. Bridge for every FP form the flagship uses (binary32) | **Proved** for scalar `FADD`, vector `FADD .4S` (per lane) and `FADDA` (as a left fold); special values exact | `Bridge.fadd32_{R1,overflow,finiteIff,relError,special}_holds`; `Bridge.faddV4S_{lane,R1,relError}_holds`; `Bridge.fadda_fold_holds` |
| 1'. Trusted extension for the forms AlphaProof rejects | `FPLean.Trusted.ISAExt` (T-3), proved conservative over AlphaProof | `stepExt_iff_step`, `base_step_not_running`, `decode_encFaddV4S`, `decode_encFaddaS` |
| 2. Cosim generalisation | **0 mismatches on hardware** (table in §3) | `ci/arm/fp_cosim.sh`, `ci/arm/prog_cosim.sh` |
| 3. Generic T2 (L2) | **Proved**: `|ŝ − s| ≤ ((1+u)^h − 1)·Σ|xᵢ| ≤ γ_h·Σ|xᵢ|` for any summation tree of depth h, with gradual underflow handled. Also an ℝ-level no-overflow condition, coverage, and the foldl corollary | `Lemmas.sumTree_error_holds`, `…_errorGamma_holds`, `…_noOverflowSuff_holds`, `higham_gamma_bound`, `foldl_fadd32_error`; witnesses `sumTree_nonvacuous`, `foldl_fadd32_nonvacuous` |
| 4. Walking skeleton, binary → ℝ | **Proved, for all n**, in AlphaProof's trusted `Specs.Dsl.subroutine_ok` form: termination, no fault, AAPCS64 return, callee-saved registers preserved, `s0` finite, error ≤ γ_{n−1}·Σ\|xᵢ\| | `Skeleton.skeleton_sum_trusted : SkeletonSumTrusted` (and the ProofLib form `skeleton_sum`); witness `skeleton_trusted_nonvacuous` (a concrete 15-step kernel-evaluated run satisfying every hypothesis) |
| 4'. Review-requested spike: all-n T1 of a loop containing vector `FADD` | **Proved** over the extended semantics (`StepReachesExt`), by segment-and-glue | `Spikes.VSum.vsum_T1 : VSumT1` (`kernels/spike_vsum`, 56 instructions) |
| 5. Proposed flagship contract | Model level (a): **proved for all n**: coverage, depth ≤ D(n) (exact closed form), accuracy, special values. Binary level (b): statement shape | `TorchSum.modelContract_neonWheel_holds`, `schedule_coverage`, `schedule_depth_le_depthD`, `torchSum_accuracy`, `modelContract_nonvacuous_554`; `VisT1`, `VisContract` (unproved shape) |
| 6. Mutation smoke | 6 mutants (4 binary, 2 model), each with a concrete counterexample **and a Lean-proved kill** | `Mutation.m{1,2,3,4}_kill`, `rev_kill`, `negZero_kill` |
| 7. This report | | |

## 2. Trusted-base delta (TRUSTED.md)

| Row | What | Status |
|---|---|---|
| T-2 | AlphaProof ISA model. Cosim evidence is now much wider: see §3 | in use |
| **T-3** (new) | `Trusted/ISAExt.lean`: semantics of vector `FADD .4S` and SVE `FADDA .S` from ASL, plus the extended relations `StepExt`/`StepsExt`/`StepReachesExt`. About 60 lines of definitions, no theorems. Proved conservative over T-2 | hardware cosim 2·10^7, 0 mismatches |
| **T-4** (new) | AlphaProof `Specs.Dsl` vocabulary (`subroutine_ok` and the rest), which now gives the trusted meaning of our binary statements. ProofLib (`AbiCallOk`, `Reaches`, Iris) is **not** trusted; its adequacy theorem connects it to T-4 | in use |
| **T-5** (new) | `.o` → code bytes (`include_bytes%` plus an `rfl` pin; the ELF symbol/offset link is checked by script) | in use |
| **T-6** (new) | PyTorch dispatch facts for the flagship: capability, the one serial `loop` call, `*out = +0`, the n < 4 path, threads | proposed (not used by any theorem yet) |
| **T-7** (new) | SVE VL = 128 for the SVE128 variant (a hypothesis) | proposed |
| **T-8** (new) | `subroutineOkExt`: `subroutine_ok` over `StepReachesExt` | proposed; used by `vsum_T1` |

No extra axioms (`ci/approved_axioms.txt` is empty).

## 3. Cosim and conformance numbers (real hardware: GitHub `ubuntu-24.04-arm`, Neoverse-N2)

| Test | Cases | Mismatches | Evidence |
|---|---:|---:|---|
| `FADD s` (AlphaProof) | 10^7 + 20,729 | 0 | `reports/phase1/hw/fp_cosim_run50702303017.txt` |
| `FADD v.4s` (T-3), full V0 + FPSR | 10^7 | 0 | same |
| `FADDA s, p, s, z.s` (T-3), 12 predicate patterns, VL = 128 | 10^7 (30,000 directed) | 0 | same |
| `FADDP s, v.2s` | 10^7 | 0 | same |
| Data-path forms: `mov s,v.s[i]`, `ldp/ldur/ldr/stp q`, `ldr/str s`, `movi`, `mov v.16b`, `whilelo` (P and NZCV), `ptrue`, `ld1w` with partial predicates and guard-page faults | 1.11·10^7 | 0 | `reports/phase1/hw/prog_cosim_run50705352114.txt` |
| The exact SVE128 tail loop of `vectorized_inner_sum` (`whilelo`/`ld1w`/`fadda`, n = 0..32, data ending at a guard page) | 10^7 | 0 | same |
| L1 model `neonWheel` vs `torch.sum` (SVE128 and DEFAULT, 1 thread) | 1,045,293 | 0 (NaN payloads included) | `reports/phase0/hw/conformance/RESULT.md` |
| L1 model vs `torch.sum` at `level_power = 5` (n ∈ [2^24+32, 2^25]) | 16 (4.6·10^8 elements) | 0 | `reports/phase1/hw/conformance_lp5/RESULT.md` |

Directed vectors are TestFloat-style: all pairs of 50 special values (±0, subnormal edges, ties, ±max,
the overflow tie, ±∞, qNaN/sNaN with distinct payloads), with every pair in every lane. Seeded random
cases mix cancellation, half-ulp ties, and subnormal and near-overflow exponents. Both sides regenerate
the cases from a seed and compare per-chunk sha256 digests; the generators are byte-identical on x86 and
aarch64. Sensitivity was checked: swapped FPAdd operands, reversed FADDA order, a wrong loop step and a
wrong branch condition are all detected. QEMU agrees everywhere too, but is not used as an oracle.

## 4. Proof costs

These are agent wall-clock times. Attempts count build iterations. Tokens are approximate (one agent per
item). Lean lines are measured with `wc -l`, including specs and comments.

| Item | Wall | Attempts | Tokens | Lean lines | Peak RSS |
|---|---|---|---|---|---|
| Scalar `FADD` bridge (Phase 0.3) | 0.5 h | ~40 | 0.35 M | 1,775 | 3.8 GB |
| Vector bridge corollaries | 0.3 h (orchestrator) | ~8 | – | 98 | 4 GB |
| ISA extension and conservativity proofs | 1.3 h (with cosim) | 7 | 0.3 M | 641 | 9.8 GB (`ISAExtDecode`; a single `decide` hit a 26 GB timeout and was split) |
| Generic T2 | 0.25 h | 6 | 0.12 M | 781 | 4.9 GB |
| Walking skeleton and mutants | 0.35 h | ~35 | 0.3 M | 1,365 | 4.7 GB |
| Flagship contract, coverage and depth (all n) | 2.5 h | ~21 | 0.25 M | 1,349 (excluding the 255-line Schedule) | 4.7 GB |
| `vsum` vector-loop T1 (all n, over `StepExt`) | 1.7 h | ~145 (mostly exploratory) | ~0.7 M | 961 (280 reusable glue) | 2.4 GB |
| Data-path cosim | ~1 h | – | 0.3 M | – | 0.9 GB |

Re-proof data point, for proof-driven development: across the three scalar `sum` binaries (`-O2`,
unroll pragma, `-mcpu=neoverse-n2`), the spec, model, T2 and IEEE/memory lemmas were reused unchanged.
The T1 script was rewritten each time, at 2–3.5× the length, with 40–73 lines reused verbatim.

## 5. Findings worth noting

- **Hardware confirms that operand order matters for NaN payloads.** Both the wheel's
  `vectorized_inner_sum` and clang's `vsum` commute some floating-point additions relative to the
  source. A source-order model differs from hardware only in the propagated NaN payload: 263 of
  1,045,293 torch cases. Bit-exact T1 must follow the binary. The real-number contract does not see
  this; mutants m3, M5 and M6 satisfy the ℝ contract and are caught only by T1.
- **The depth of PyTorch's cascade is not monotone in n.** D(2^24+31) = 192 but D(2^24+32) = 125,
  because `level_power` steps up. Growth is O(n^¼): 33 at n ≈ 500, 95 at 4·10^6, 192 at 1.7·10^7, and
  463 at 2^31. It is not logarithmic, so it would be wrong to call this pairwise summation.
- **Astra's depth bound** `3B + ⌊m/B³⌋ + 18` is proved to be an upper bound. It is tight to 2 at large
  m and loose for small m (66 against an exact 8–64). The contract uses the exact closed form `depthD`.
- **FADDA tail:** GCC's SVE128 tail steps by a constant 4, so it is correct only at VL = 128. This is
  formalised as an entry invariant (T-7).

## 6. Open problems

1. **Flagship binary T1 (`VisT1`) is unproved.** That is Phase 2+ work. The route is chosen and
   demonstrated: segment-and-glue (`vsum_spike.md`). It has about 73 segment boundaries (72 vector
   `FADD`s and 1 `FADDA`), and the spike author estimates 2–4 agent-days. The real risks:
   - the ProofLib stepper on 128-bit lane state;
   - negative-offset loads;
   - the `i & mask` cascade invariant over symbolic m;
   - the SVE predicate state across the tail loop.
2. Two copies of `subroutineOkExt` (VSum, TorchSum) must be unified into `lean/FPLean/Trusted/`
   before approval.
3. **The trusted-form binary statements need a writable buffer** (`↦ₛ`). The ProofLib form allowed a
   read-only fraction. The contract's `pointsToBytesRO` for the input is untested against a proof.
4. **The model-level contract covers n < 4 (`row_sum`), but the binary-level shape (b) does not:**
   `vectorized_inner_sum` runs only for n ≥ 4. Covering n < 4 needs either the glue callback verified
   or T-6(c) trusted.
5. **FPSR policy (owner decision):** (b) states `FPSR' = FPSR ||| flags` (exact OR over all
   additions). The frozen contract would say only "flags are only set".
6. **Bridge gaps (minor):**
   - IXC and UFC in the finite case are not stated;
   - the bits of an exact-zero result `x + (−x)` (+0 under RNE) are not stated.
7. `depthNZ`, which is 6 tighter for large n, is not used in the contract.
8. `level_power ≥ 6` (n > 2^28, more than 1 GiB of input) is not conformance-tested.
9. **Infrastructure:**
   - CI builds ProofLib in the Lean job; it is green, and the job has a 150 min timeout.
   - `ISAExtDecode` needs about 10 GB, so it is built last via the audit module.
   - A `maxRecDepth` quirk around `ovfThreshold32` needs `local irreducible` or a raised limit.
10. **Novelty:** TensorLean (arXiv 2612.05654) needs a careful re-read before any paper claim.

## 7. Proposed statements for approval at Checkpoint 1

All files start with `-- STATUS: PROPOSED (not approved)`.

| File | Statements |
|---|---|
| `lean/FPLean/Bridge/SpecFAdd32.lean` | definitions `toReal32`, `roundRNE32`, `F32`, `EvenF32`; `RoundRNE32_{Nearest,TieEven,Threshold}`, `FAdd32_{R1,Overflow,FiniteIff,RelError,Special}` |
| `lean/FPLean/Bridge/SpecVector.lean` | `FaddV4S_{Lane,R1,RelError}`, `Fadda_Fold` |
| `lean/FPLean/Trusted/ISAExt.lean` | **trusted definitions** (T-3): `decodeExt`, `execFaddV4S`, `execFaddaS`, `StepExt`, `StepsExt`, `StepReachesExt` |
| `lean/FPLean/Lemmas/SumTree.lean`, `SpecSumTree.lean` | `SumTree`, `exact`, `sumAbs`, `NoOverflow`, `u32`, `gamma32`; `SumTree_{Error,ErrorGamma,NoOverflowSuff,Coverage}`, `HighamGammaBound`, `Foldl_FAdd32_{Error,NoOverflowSuff}` |
| `lean/FPLean/Kernels/TorchSum/Schedule.lean` | the L1 schedule model (`schedule`, `torchSum`, `Variant.neonWheel`): versioned, needs review |
| `lean/FPLean/Kernels/TorchSum/Spec.lean` | **the flagship contract**: scope, `depthD`, `Admissible`, `ModelContract` (proved), and the binary shape `subroutineOkExt`, `visSpec`, `VisT1`, `VisContract`, `VL128` |
| `lean/FPLean/Skeleton/SpecReal.lean`, `Spec.lean`, `SpecTrusted.lean` | `SumAdmissible`, `SumAccurate`, `SkeletonSum`, `SumT1Trusted`, `SkeletonSumTrusted` |
| `lean/FPLean/Spikes/{Add,Sum,SumUnroll2,SumN2,VSum}/Spec*.lean` | spike T1 statements (`AddT1`, `SumT1`, …, `VSumT1`, `subroutineOkExt`) |

Decisions requested from the owner:
1. Approve or amend the contract (`TorchSum/Spec.lean`), including the FPSR policy and the n ≥ 4
   boundary for the binary statement.
2. Approve trusted rows T-3 through T-8.
3. Confirm the T1 route: segment-and-glue over the separate `StepExt` relation (recommended), or a
   patched vendor fork.
4. Approve the scope hypotheses: single thread, contiguous float32, SVE128 at VL = 128 or DEFAULT,
   FPCR = 0.

## 8. Fable review

See `reports/reviews/2026-12-21-fable-phase1.md`; the key points are summarised below.
