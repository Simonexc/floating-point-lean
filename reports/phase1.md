# Phase 1 report: bridge and walking skeleton (Checkpoint 1)

Session 2026-12-21 on the x86 VM. Hardware evidence comes from the GitHub ARM runner, SVE VL = 128.
GitHub assigns either a **Neoverse-N2 or a Neoverse-V3** to that runner; the CPU of every run is
recorded in §3 (an earlier version of this report said "N2" for all runs, which was wrong). This
continues automatically from the Phase 0 GO (`reports/phase0.md`).

**Updated after the Astra Checkpoint 1 review** (`reports/reviews/2026-12-21-astra-checkpoint1.md`,
brief `tasks/CP1_FIXES.md`): numbers are corrected in place and every change is listed in §9.

Sub-reports:
- `reports/phase1/contract.md` (v1) and `reports/phase1/contract_v2.md` (v2, after the review)
- `reports/phase1/skeleton_v2.md`
- `reports/phase1/sve_spike.md`
- `reports/phase1/vsum_spike.md`
- `tests/mutation/README.md`
- `lean/FPLean/Trusted/README.md`
- `tests/fp_cosim/README.md`

**Every statement was PROPOSED (not approved) until Checkpoint 1; since 2026-12-22 the statuses are those of §14** (approved list: `ci/approved_statements.txt`; binary-level statements still proposed). Every *theorem* listed here is proved; the binary-level
statements `VisT1`, `VisContract` and the `*V2_*` binary statements are **stated, not proved** (they are
the Phase 2 target). There is no
`sorry`, `native_decide`, `bv_decide`, `implemented_by`, `extern` or new axiom. The build-time axiom
audit (`lake build AxiomAuditBuild`, allowlist `propext`, `Classical.choice`, `Quot.sound`) checks
**every** declaration in `FPLean.*`, internal and private names included (at the round-4 head
`f093cce`: 2,329 theorems and 875 other declarations, 0 violations; the earlier count of 510 skipped
internal names, see §9), rejects `axiom` declarations, requires the headline theorems (81, with their
printed types hashed and no elision `⋯` allowed) and that every file under `lean/FPLean/` is imported,
and fails if a headline statement depends on a definition from a file not recorded in
`ci/statements.sha256` (48 recorded files). Five audit fixtures show it failing (`ci/audit_fixtures/`). A full `lake build` of the project takes about 6 s
incrementally; the clean ProofLib build is about 10 min with a 5.6 GB peak.

## 1. Results

**Claim qualifiers.** Every binary-level row below (items 4, 4', 5 and 5') is stated with the trusted
judgment and carries the standard qualifiers accepted at Checkpoint 1 ([`TRUSTED.md`, "Claim
qualifiers"](../TRUSTED.md#claim-qualifiers)): eventual outcome, not first return; no execution
confinement; no proof that an actual `ret` ran.

| Item (tasks/PHASE0_1.md §5) | Result | Key theorems / evidence |
|---|---|---|
| 1. Bridge for every FP form the flagship uses (binary32) | **Proved** for scalar `FADD`, vector `FADD .4S` (per lane) and `FADDA` (as a left fold); special values exact | `Bridge.fadd32_{R1,overflow,finiteIff,relError,special}_holds`; `Bridge.faddV4S_{lane,R1,relError}_holds`; `Bridge.fadda_fold_holds` |
| 1'. Trusted extension for the forms AlphaProof rejects | `FPLean.Trusted.ISAExt` (T-3), proved conservative over AlphaProof | `stepExt_iff_step`, `base_step_not_running`, `decode_encFaddV4S`, `decode_encFaddaS` |
| 2. Cosim generalisation | **0 mismatches on hardware** (table in §3) | `ci/arm/fp_cosim.sh`, `ci/arm/prog_cosim.sh` |
| 3. Generic T2 (L2) | **Proved**, for any summation tree of depth h whose leaves are finite and whose additions do not overflow: `|ŝ − s| ≤ ((1+u)^h − 1)·Σ|xᵢ|`, and, if moreover `h·u < 1`, `≤ γ_h·Σ|xᵢ|`; gradual underflow handled. Also an ℝ-level no-overflow condition, coverage, and the foldl corollary | `Lemmas.sumTree_error_holds`, `…_errorGamma_holds`, `…_noOverflowSuff_holds`, `higham_gamma_bound`, `foldl_fadd32_error`; witnesses `sumTree_nonvacuous`, `foldl_fadd32_nonvacuous` |
| 4. Walking skeleton, binary → ℝ (v1) | **Proved**, but its real-number hypothesis `(n−1)·u < 1` makes it **empty for n ≥ 2^24+1** (superseded by v2, next row), in AlphaProof's trusted `Specs.Dsl.subroutine_ok` form: termination, no fault, AAPCS64 return, callee-saved registers preserved, `s0` finite, error ≤ γ_{n−1}·Σ\|xᵢ\| | `Skeleton.skeleton_sum_trusted : SkeletonSumTrusted` (and the ProofLib form `skeleton_sum`); witness `skeleton_trusted_nonvacuous` (a concrete 15-step kernel-evaluated run satisfying every hypothesis) |
| 4 (v2). Skeleton v2 | **Proved**: the primary guarantee is now the power-form bound `|ŝ − s| ≤ ((1+u)^{n−1} − 1)·Σ|xᵢ|` for every n (v1's real spec was empty for n ≥ 2^24+1); γ is a conditional corollary; v2 ⇒ v1 proved | `Skeleton.skeleton_sum_trusted_v2`, `skeleton_v1_of_v2`, `v2_nonvacuous_large`, `skeleton_v2_nonvacuous_small` |
| 4'. Review-requested spike: all-n T1 of a loop containing vector `FADD` | **Proved** over the extended semantics (`StepReachesExt`), by segment-and-glue | `Spikes.VSum.vsum_T1 : VSumT1` (`kernels/spike_vsum`, 56 instructions) |
| 5. Proposed flagship contract | Model level (a): **proved for all n**: coverage, depth ≤ D(n) (closed form; equality to the exact depth is measured, not proved), accuracy, special values. Binary level (b): statement shape | `TorchSum.modelContract_neonWheel_holds`, `schedule_coverage`, `schedule_depth_le_depthD`, `torchSum_accuracy`, `modelContract_nonvacuous_554`; `VisT1`, `VisContract` (unproved shape) |
| 5 (v2). Contract v2 | Frozen reference budget `refDepthD` independent of `Schedule.lean`; safety unconditional, accuracy conditional; special values (+0, quiet NaN, ∞ sign, FPSR bits) specified. Model level **proved** for all n (and v2 ⇒ v1); binary level: `VisT1V2 ⇒ VisContractV2` proved, T1 itself unproved (Phase 2) | `scheduleCertifiesV2_neonWheel`, `torchSumContractV2_neonWheel`, `modelContractV1_of_V2`, `visContractV2_of_visT1V2`, `visContract_of_visContractV2` |
| 5'. SVE-state spike | **Proved**: VL is preserved by every step; the predicated SVE128 tail (`whilelo`/`ld1w`/`fadda`, ≤ 8 elements) runs as a full-state `StepReachesExt` block; composition with ProofLib segments on both sides | `stepExt_vlLen`, `StepReachesExt.with_vlLen`, `sveTailBlock`, `segment_then_tail`, `tail_then_segment` |
| 6. Mutation smoke | 6 mutants (4 binary, 2 model), each with a concrete counterexample **and a Lean-proved kill** | `Mutation.m{1,2,3,4}_kill`, `rev_kill`, `negZero_kill` |
| 7. This report | | |

## 2. Trusted-base delta (TRUSTED.md)

| Row | What | Status |
|---|---|---|
| T-2 | AlphaProof ISA model. Cosim evidence is now much wider: see §3 | in use |
| **T-3** (new) | `Trusted/ISAExt.lean`: semantics of vector `FADD .4S` and SVE `FADDA .S` from ASL, plus the extended relations `StepExt`/`StepsExt`/`StepReachesExt`. About 60 lines of definitions, no theorems. Proved conservative over T-2 | hardware cosim 2·10^7, 0 mismatches |
| **T-4** (new) | AlphaProof `Specs.Dsl` vocabulary (`subroutine_ok` and the rest), which now gives the trusted meaning of our binary statements. ProofLib (`AbiCallOk`, `Reaches`, Iris) is **not** trusted; its adequacy theorem connects it to T-4. **Corrected:** `Program.pureMem` is the full modelled syscall table (our code has no trap instructions, checked by script); every path reaches *some* state satisfying the whole outcome (not necessarily the first return; zero steps possible when `x30₀ = entry`), and the post constrains that state only, not intermediate accesses (corrected in round 3; earlier text said "first returned state"); the judgment assumes a 48-bit address space and unlimited resource limits | in use |
| **T-5** (new) | `.o` → code bytes (`include_bytes%` plus an `rfl` pin; the ELF symbol/offset link is checked by script) | in use |
| **T-6a–f** (new) | PyTorch dispatch facts, one row each: capability selection (with the BF16 condition), n = 0 (`zero_()`, no kernel), output fill and `*out +=`, the one serial `loop` call, the n ≥ 4 call, the n = 1..3 `row_sum` path | proposed (not used by any theorem yet) |
| **T-7** (new) | SVE VL = 128 for the SVE128 variant (a hypothesis) | proposed |
| **T-8** (new) | `subroutineOkExt`: `subroutine_ok` over `StepReachesExt`, now a **single** definition in `Trusted/Judgment.lean` | proposed; used by `vsum_T1` and the v1/v2 flagship statements |
| **T-9** (new) | FPCR = 0 at kernel entry (probed from Python around the call only) | proposed assumption |
| **T-10** (new) | the compiled Lean model executables that produce the hardware expectations | proposed; cross-checked in CI against **two** kernel-evaluated witnesses (`torchsum_model` only, `n = 4` and `n = 554`); `fp_cosim_model`, `prog_cosim_model` and `cosim_model` have no kernel-evaluated cross-check |
| **T-11** (new in round 2) | Wheel → bytes: the pinned wheel's sha256 → `libtorch_cpu.so` sha256 → the instruction words of the listings at their addresses (manifest `kernels/torch_sum/wheel/bytes.sha256`) → `Spikes/SveTail/Atoms.lean` | proposed; **hold** until the round-3 gate hardening (fail-closed trap scan, complete manifest, single pinned install) has a green run |

No extra axioms (`ci/approved_axioms.txt` is empty).

## 3. Cosim and conformance numbers (real hardware: GitHub `ubuntu-24.04-arm`, CPU per run)

All of the following now run on **every push** as blocking gates (`ci/arm_experiments.sh`), against
expectations bound to the current Lean models (§9, B2). The numbers below are from the two runs after
the corrections; both CPUs pass everything.

| Test | Cases | Neoverse-N2 (run 50773983031) | Neoverse-V3 (run 50772885339) |
|---|---:|---:|---:|
| `FADD s` (AlphaProof) | 10^7 (+ 20,729 in the scalar CI step) | 0 | 0 |
| `FADD v.4s` (T-3), full V0 + FPSR | 10^7 | 0 | 0 |
| `FADDA s, p, s, z.s` (T-3), 12 predicate patterns, VL = 128 | 10^7 (30,000 directed) | 0 | 0 |
| `FADDP s, v.2s` | 10^7 | 0 | 0 |
| 14 data-path programs, 10^7 cases **each** (1.4·10^8): `mov s,v.s[i]`, `ldp/ldur/ldr/stp q`, `ldr/str s`, `stp/ldp d`, `ldr/str x`, `movi`, `mov v.16b`, `whilelo` (P and NZCV), `ptrue`, `ld1w` (partial predicates, guard-page faults), `csel`/`asr`/`sbfx`/`clz`/`tst`, and the SVE128 tail loop | 1.4·10^8 | 0 | 0 |
| L1 model `neonWheel` vs `torch.sum` (SVE128 and DEFAULT, 1 thread), compared against the committed Lean model output | 1,045,293 cases (1.42·10^8 elements) | 0 | 0 |

Earlier runs, for the record (CPU from each run's `hardware.txt`): FP cosim run 50702303017 on N2
(0 mismatches); program cosim run 50705352114 on **V3** (10^6 per program, 0); main conformance run
50699988780 on **V3** (0); `level_power = 5` conformance run 50704564773 on N2: **16 cases, 326,031,569
elements, n from 16,777,248 to 33,556,907** (0 mismatches; earlier text said 4.6·10^8 and "to 2^25").
So every hardware result now holds on N2, and the main ones also on V3. 1,022,984 of the 1,045,293
conformance cases have n ≤ 200 (484 of them fixed cases; earlier text said 1,022,500); large n is covered by the cascade-threshold cases and lp5.

What the corpora do **not** cover: the `tail` program takes n (x5) and the data pointer (x6) as
inputs, so the instructions computing them in the binary are not part of it, and only part of the
cases put the data at the guard page; instruction-cosim hardware starts every case from FPSR = 0 (the whole-kernel torch conformance neither resets nor reads FPSR), so preservation of
already-set sticky bits is checked only by the model; VL = 128 cannot exercise the zeroing of Z bits
above 128; `level_power ≥ 6` is not conformance-tested. Before gen version 2, the FADDA directed pairs
were not guaranteed to be the first addition (the target lane could be inactive or preceded by other
active lanes); now they are, except for the 2 of 12 predicate patterns with **no active lane**
(`0x0000`, `0xeeee`): their 5,000 directed cases perform no addition and test only that FADDA returns
the accumulator unchanged.

Directed vectors are TestFloat-style: all pairs of 50 special values (±0, subnormal edges, ties, ±max,
±2^104 (one ulp of max finite; the exact overflow tie max + 2^103 is **not** a directed value, an
earlier text said it was), ±∞, qNaN/sNaN with distinct payloads), with every pair in every lane. Seeded random
cases mix cancellation, half-ulp ties, and subnormal and near-overflow exponents. Both sides regenerate
the cases from a seed and compare per-chunk sha256 digests; the generators are byte-identical on x86 and
aarch64. Planted mismatches now demonstrate that every gate fails (§9). The cosim agent also reports a sensitivity check: swapped FPAdd operands, reversed FADDA order, a wrong
loop step and a wrong branch condition are all detected. It ran under QEMU and no log of it is
committed. QEMU agrees everywhere too, but is not used as an oracle.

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
| *Corrections pass (CP1_FIXES):* contract v2, model level + v2 ⇒ v1 | 0.4 h | ~30 | ~0.3 M | 1,247 | – |
| *Corrections pass:* skeleton v2 (power form, v2 ⇒ v1, witnesses) | 0.05 h | 4 | ~0.1 M | 314 | – |
| *Corrections pass:* SVE-state spike (VL preservation, tail block, re-entry) | 1.0 h | ~65 | ~0.3 M | 1,407 | 1.35 GB |

Re-proof data point, for proof-driven development: across the three scalar `sum` binaries (`-O2`,
unroll pragma, `-mcpu=neoverse-n2`), the spec, model, T2 and IEEE/memory lemmas were reused unchanged.
The T1 script was rewritten each time, at 2–3.5× the length, with 40–73 lines reused verbatim.

## 5. Findings worth noting

- **Hardware confirms that operand order matters for NaN payloads.** Both the wheel's
  `vectorized_inner_sum` and clang's `vsum` commute some floating-point additions relative to the
  source. A source-order model differs from hardware only in the propagated NaN (sign and payload): 123,701 of
  1,045,293 torch cases (corrected; first reported as 263). Bit-exact T1 must follow the binary. The real-number contract does not see
  this. Mutants M5 (proved accurate for all inputs), M6 (accurate on its counterexample) and m3 (a T1
  refutation only) are caught by T1, not by the ℝ accuracy clause (narrowed after the Astra review, N1).
- **The depth of PyTorch's cascade is not monotone in n.** D(2^24+31) = 192 but D(2^24+32) = 125,
  because `level_power` steps up. Growth is O(n^¼): 33 at n ≈ 500, 95 at 4·10^6, 192 at 1.7·10^7, and
  a running maximum of 463 for n ≤ 2^31 (at n = 2,139,095,071; D(2^31) itself is 461). It is not logarithmic, so it would be wrong to call this pairwise summation.
- **Astra's depth bound** `3B + ⌊m/B³⌋ + 18` is proved to be an upper bound on `depthD`. It is within 2
  of the running maxima at large m and loose for small m (66 against D(4) = 15). As a budget it would
  be weaker accuracy but a *stronger* admissibility hypothesis. The contract uses the closed form
  `depthD` (proved ≥ the schedule's depth).
- **FADDA tail:** GCC's SVE128 tail steps by a constant 4, so it is correct only at VL = 128. This is
  formalised as an entry invariant (T-7).

## 6. Open problems

1. **Flagship binary T1 (`VisT1V2`) is unproved.** That is Phase 2+ work. The SVE-state spike
   (`sve_spike.md`) answers the specific risk Astra raised (S5): VL is carried across ProofLib
   segments by a general lemma, and the tail runs as a full-state block, with generic composition
   lemmas for ProofLib on both sides. Round 2 (§10, S12) instantiated them once: `sve_chain` runs 17
   real words (a 9-word prefix with FADD .4S, the predicated tail, a one-instruction ProofLib suffix),
   and P, FFR and VL are proved preserved across any prefix of non-SVE, non-SVC instructions plus
   vector FADD (`StepReachesExt.with_sve_of_restricted`). P is not preserved across arbitrary segments
   (an SVC would havoc it). Remaining risks:
   the 4-level cascade invariant against `Schedule.lean` (dominant), 72 FADD crossing sites with up to
   32 live vector registers and spills, an array-split lemma for the input `ptsTo`, and the prefix
   segment's exit invariant (remainder ≤ 7). **Revised estimate: at least 5 agent-days; the upper bound is
   unknown until the two de-risking spikes below are done.** Basis: a measured floor (vsum's 17 lines
   per instruction × 369 instructions ≈ 11 h) plus unmeasured terms: FADD crossings 8–12 h, cascade
   invariant 15–25 h, SVE tail 1–3 h, integration 4–8 h (sum 40–65 h). The build-count cross-check
   (1,000–2,000 builds at 15–25 per hour) gives 40–133 h, so the guessed terms could be off by 2×. The
   2–4 day estimate is withdrawn. The 72 FADD crossings are a cost of route (a) only; the alternative
   (a patched vendor decoder, route b) has not been costed. Two de-risking spikes are proposed before committing: one unrolled
   8-accumulator body as a single ProofLib segment (time and RSS), and one cascade promotion step
   against `Schedule.addRows`.
2. ~~Two copies of `subroutineOkExt`~~: unified in `Trusted/Judgment.lean` (§9).
3. **The trusted-form binary statements need a writable buffer** (`↦ₛ`). The ProofLib form allowed a
   read-only fraction. The contract's `pointsToBytesRO` for the input is untested against a proof.
4. **The model-level contract covers n < 4 (`row_sum`), but the binary-level shape (b) does not:**
   `vectorized_inner_sum` runs only for n ≥ 4. Covering n < 4 needs either the glue callback verified
   or T-6f trusted.
5. **FPSR policy (owner decision):** v2 puts the exact OR (`FPSR' = FPSR ||| flags`) in the versioned
   T1 and only "IOC/OFC/UFC/IXC may be set, nothing cleared" in the contract (`FpsrPost`).
6. **Bridge gaps (minor):**
   - IXC and UFC in the finite case are not stated;
   - the bits of an exact-zero result `x + (−x)` (+0 under RNE) are not stated.
7. `depthNZ`, which is 6 tighter for large n, is not used in the contract; contract v2 freezes the
   independent reference `refDepthD` (= `depthD`) and leaves a tighter budget to a possible v3.
8. `level_power ≥ 6` (n > 2^28, more than 1 GiB of input) is not conformance-tested.
9. **Infrastructure:**
   - CI builds ProofLib in the Lean job; it is green, and the job has a 150 min timeout.
   - `ISAExtDecode` needs about 10 GB, so it is built last via the audit module.
   - A `maxRecDepth` quirk around `ovfThreshold32` needs `local irreducible` or a raised limit.
10. **Novelty:** TensorLean (arXiv 2612.05654) needs a careful re-read before any paper claim.

## 7. Proposed statements for approval at Checkpoint 1

Until Checkpoint 1 all files started with `-- STATUS: PROPOSED (not approved)`; their statuses since the owner decisions are in §14 and `ci/approved_statements.txt`. The table names the files as they were at Checkpoint 1; the mixed ones were split afterwards (§15).

| File | Statements |
|---|---|
| `lean/FPLean/Bridge/SpecFAdd32.lean` | definitions `toReal32`, `roundRNE32`, `F32`, `EvenF32`; `RoundRNE32_{Nearest,TieEven,Threshold}`, `FAdd32_{R1,Overflow,FiniteIff,RelError,Special}` |
| `lean/FPLean/Bridge/SpecVector.lean` | `FaddV4S_{Lane,R1,RelError}`, `Fadda_Fold` |
| `lean/FPLean/Trusted/ISAExt.lean` | **trusted definitions** (T-3): `decodeExt`, `execFaddV4S`, `execFaddaS`, `StepExt`, `StepsExt`, `StepReachesExt` |
| `lean/FPLean/Lemmas/SumTree.lean`, `SpecSumTree.lean` | `SumTree`, `exact`, `sumAbs`, `NoOverflow`, `u32`, `gamma32`; `SumTree_{Error,ErrorGamma,NoOverflowSuff,Coverage}`, `HighamGammaBound`, `Foldl_FAdd32_{Error,NoOverflowSuff}` |
| `lean/FPLean/Kernels/TorchSum/Schedule.lean` | the L1 schedule model (`schedule`, `torchSum`, `Variant.neonWheel`): versioned, needs review |
| `lean/FPLean/Kernels/TorchSum/Spec.lean` | **the flagship contract**: scope, `depthD`, `Admissible`, `ModelContract` (proved), and the binary shape `subroutineOkExt`, `visSpec`, `VisT1`, `VisContract`, `VL128` |
| `lean/FPLean/Skeleton/SpecReal.lean`, `Spec.lean`, `SpecTrusted.lean` | `SumAdmissible`, `SumAccurate`, `SkeletonSum`, `SumT1Trusted`, `SkeletonSumTrusted` |
| `lean/FPLean/Spikes/{Add,Sum,SumUnroll2,SumN2,VSum}/Spec*.lean` | spike T1 statements (`AddT1`, `SumT1`, …, `VSumT1`) |
| `lean/FPLean/Trusted/Judgment.lean` | **trusted definition** (T-8): the single `subroutineOkExt` |
| `lean/FPLean/Kernels/TorchSum/SpecV2.lean` | **contract v2**: `refDepthD` and its closure, `AdmissibleFor`, `SumPost` (accuracy conditional, special values unconditional), `TorchSumContractV2`, `FpsrPost`, `VisContractWith`, `VisContractV2_{SVE128,DEFAULT}` |
| `lean/FPLean/Kernels/TorchSum/T1V2.lean` | versioned T1 in the v2 shape: `VisT1V2With`, `VisT1V2_{SVE128,DEFAULT}` (exact NaN payloads and flags) |
| `lean/FPLean/Skeleton/SpecTrustedV2.lean` | `SumAdmissibleV2`, `SumAccurateV2`, `SkeletonSumTrustedV2`, `SkeletonSumTrustedV2Gamma` |
| `lean/FPLean/Spikes/SveTail/Spec.lean` | spike: `TailPre`, `TailPost`, `SveTailBlock` |

The file table above lists the PROPOSED statements as of Checkpoint 1. Round 2 added
`Kernels/TorchSum/CertificateV2.lean` (`ScheduleCertifiesV2`, moved unchanged out of a proof file) and
`Kernels/TorchSum/SpecV2_1.lean` (contract v2.1, an owner option beside v2). Round 3 added
`Kernels/TorchSum/SpecV2_2.lean` (contract v2.2, an owner option beside v2.1) and
`Kernels/TorchSum/StatementInputs.lean` (`NoUFC` and the concrete witness inputs that headline
theorems mention, moved unchanged out of proof files so that their meaning is hashed).

### Owner decisions (consolidated after round 4; round-5 notes added) — DECIDED 2026-12-22

**Decided.** On 2026-12-22 the owner approved every recommendation below ("approve all
recommendations"); the record is `reports/decisions/2026-12-22-checkpoint1.md`, and §14 says how it was
applied. The options and positions are kept for history.


This list holds decisions only. "Astra" and "Fable" below are the round-4 reviews
(`reports/reviews/2026-12-21-astra-round4.md`, `…-fable-round4-independent.md`); earlier rounds'
positions are kept where they still apply. Round 4 fixed the items those reviews marked as fixable by
the agent (§12); whether anything fixable remains is for the next independent review to say.

1. **Contract at model level: v2, v2.1 or v2.2, and how much ∞ coverage.**
   - Options: (a) approve v2 (`TorchSumContractV2`); (b) approve v2.1 (`TorchSumContractV2_1`): +0 for
     every all-signed-zero input whatever `*out` is (the all-zero condition includes `o` being a
     signed zero), the sign of ∞ whenever every finite input has the infinity's sign (decides
     `[+∞, maxFinite, 0, 0]`); (c) approve v2.2 (`TorchSumContractV2_2` = v2.1 plus `InfSignPost`) with
     its **proved sufficient condition**: the sign of ∞ is fixed when the budget-scaled magnitude of
     the opposite-sign finite parts (with `*out`) stays below the overflow threshold; this decides
     `o = +0`, `x = [+∞, maxFinite, −1, +0]`, which v2.1 leaves open (v2.1 allows `−∞`,
     `v2_1_allows_negInf_astra`; v2.2 rejects it, `v2_2_kills_negInf_astra`); (d) none yet.
   - **1a. Stronger ∞ coverage later (separate from (c)).** v2.2's test is sufficient, not necessary:
     on `o = +0`, `x = [+∞, −maxFinite, +0, +0]` no addition can overflow downwards (argued, not proved:
     the only negative finite input is `−maxFinite`), yet the budget test fails (proved) and v2.2 still accepts `−∞` (`v2_2_allows_negInf_negMax`; `contract_v2.md` §9, *Scope*). Options: accept v2.2's
     coverage as final, or require a stronger clause (the ∞ sign whenever opposite-sign overflow is
     impossible under any tree) as a later, strictly stronger version.
   - Scope of the proofs: every Neon-family variant (`Variant.IsNeonFamily`, including `neonWheel`),
     not the other variants `Schedule.lean` defines; the general-`o` form holds for nonempty calls,
     and the model contract fixes `o = +0`. v2.2 ⇒ v2.1 for the post, the model contract and the binary
     contract, and T1 (v2 shape) ⇒ binary v2.2 (`visContractV2_2_*_of_visT1V2`), so v2.2 costs
     Phase 2 nothing beyond T1. The FPSR mask is **not** part of this decision (decisions 4 and 5).
   - Astra: approve v2.2 with its actual sufficient condition; decide explicitly whether stronger
     coverage is required later. Fable: v2.2 (strictly stronger, proved at model level).
   - Mine: **(c), v2.2; 1a: accept its coverage for CP1 and revisit only if a consumer needs the
     stronger clause.**
2. **Frozen accuracy budget.**
   - Options: (a) freeze `refDepthD` (= `depthD`; 461 at n = 2^31); (b) a tighter `depthNZ`-based
     budget now. (The shared depth-3 budget of round 2 is withdrawn: it is disproved,
     `s10_not_depth3`.)
   - Astra: freeze `refDepthD`; the withdrawal is correct. Fable: freeze `refDepthD`.
   - Mine: **(a)**.
3. **Meaning of the judgment** (T-4 ii, T-8). The trusted judgment says every path reaches *some*
   state with `Returned ∧ CC ∧ post`; it may pass a returned-looking state that fails the post, and
   succeeds in zero steps if `x30₀ = entry` and the post already holds. It is AlphaProof Code's
   `subroutine_ok` semantics, and ProofLib's adequacy theorem targets it. Three separate
   sub-decisions:
   - **3a. First return.** Options: (i) accept the eventual outcome as the T-4 residual;
     (ii) require first-return semantics as a new trusted judgment (Phase 2 proofs could then no
     longer use ProofLib's adequacy theorem unchanged); (iii) keep the judgment and prove first return
     as a corollary under extra entry hypotheses, porting a vendor lemma to `StepExt`. Two vendor
     lemmas do this for `Program.pureMem`:
     - `subroutine_ok_stepsUntil_of_sentinel_lr_proof` (`Arm64/Testing/Proofs/SpecAdequacyKit.lean:854`),
       the closer one: from `subroutine_ok` and a sentinel hypothesis (every state reachable from
       entry whose PC equals `x30₀` fetches nothing) it gives the first-return `StepsUntil` and the
       outcome;
     - `steps_to_stepsUntil_subroutineStop` (`Equivalence/Proofs/NoSvcTrace.lean:2149`), which
       discharges that sentinel hypothesis (it is established inside its proof). Its prerequisites
       are: `ElfCodeLoaded img s0.mem` (the whole ELF image loaded at entry); a run that has returned
       (`Returned`) together with an existing `Steps` execution reaching it; `x30₀` not executable at entry
       (`canExec … = false`); every executable address covered by an `rx` segment of the image
       (executable-image coverage); the image well-formed; and no `svc`/`msr tpidr` in the image
       (`RxNoSvc`, `RxNoMsrTpidr`), which make permissions **preserved** along the run.
     The flagship's `VisCodeAt` (`Kernels/TorchSum/SpecV2Binary.lean` since the Checkpoint 1 split; formerly `SpecV2.lean:235–239`) states only that the
     function's own code words are present; it does **not** establish `ElfCodeLoaded` for a full image,
     so a port to `StepExt` needs that (or a weaker image condition proved sufficient) as an extra
     entry hypothesis.
     "`x30₀` outside the function" alone does not suffice: without coverage and preservation (or
     confinement, 3b) the run could make `x30₀` executable. Any first-return option needs an
     **LR-entry policy**: which `x30₀` values the statement admits (today any value, including the
     entry PC).
   - **3b. Execution confinement** (the run stays inside the function's code and its callees). Not
     stated by the judgment; one route to 3a(iii)'s preservation condition. Options: accept as a
     residual, or state it as a separate Phase 2 property.
   - **3c. Return by an actual `ret`.** `Returned` checks PC, SP and the running status of the final
     state. Whether a `ret` instruction was executed is a property of the last **transition**, not of
     the final state, so it cannot be added to the existing post; it needs a trace-level statement.
     Options: accept as a residual, or require a trace-level statement in Phase 2.
   - Astra: accept the eventual outcome for CP1 evidence; target first return for Phase 2 with
     explicit LR and preservation/confinement conditions; decide actual `ret` separately. Fable: 3a
     (i) now and (iii) as a Phase 2 corollary under "`x30₀` not executable"; 3b and 3c residuals.
   - Mine: **3a (i) now, (iii) as a Phase 2 corollary with the LR-entry policy "`x30₀` not executable
     at entry", plus `ElfCodeLoaded`, executable-image coverage and the image conditions as entry
     hypotheses; 3b and 3c accepted as residuals, written into every claim.**
4. **Binary-level statements** (`VisContractV2_*`, `VisContractV2_1_*` or `VisContractV2_2_*`,
   `VisT1V2_*`; v1 `VisT1`, `VisContract`).
   - Options: approve now, or keep them as the Phase 2 target without approval. Shape choices inside
     them: general initial `*out = o` (vs `o = +0`); `n ≥ 4` only, with `row_sum` (1 ≤ n < 4) as a
     separate scheduled statement; `visMaxN = 2^61`, with `n ≤ 2^46` proved as a **necessary** bound
     (not an exact characterisation of realisable inputs); the FPSR mask of the binary post
     (`0x1D` = `IOC|OFC|UFC|IXC` in v2's `visContractPost`, `0x15` = `IOC|OFC|IXC` in v2.1's and
     v2.2's; corrected in round 4, earlier text said `0x19`, which would allow UFC and forbid OFC).
   - **4a. The 48-bit input bound** (`contract_v2.md` §5): state it directly in the statement, or keep
     it derived from the judgment's 48-bit hypothesis. Astra: keep it derived. Fable: keep it
     derived. Mine: **keep it derived**.
   - Astra: hold approval; general `o`, `4 ≤ n < 2^61`, separate short-input work. Fable: do not
     approve yet; target the v2.2 binary shape.
   - Mine: **do not approve yet**; adopt the shape choices as listed, in the shape of decision 1.
5. **FPSR policy.** Exact OR of the flags in the versioned T1, only "these bits may be set, nothing
   cleared" in the contract. Mask `0x1D` (v2's binary post) or **`0x15`** (`IOC|OFC|IXC`, v2.1's and
   v2.2's binary post; `fpAdd` never sets UFC, proved, `fpAdd32_noUFC`; the values are pinned by
   `fpsrExcMask_v2_eq` and `fpsrExcMask_v2_1_eq`).
   - **5a. IOC/OFC on admissible inputs** (`contract_v2.md` §5): exclude invalid-operation and overflow
     flags on admissible inputs in the contract now, or defer. Astra: defer. Fable: defer. Mine:
     **defer**.
   - Astra: exact versioned T1 and contract mask `0x15`. Fable: mask `0x15` (its table said `0x19`
     as worded; the other review showed the value is `0x15`). Mine: **approve, with mask 0x15**.
6. **Trusted rows** (`TRUSTED.md`).
   - Astra: confirm the CP0 baseline; approve T-3 narrowly, T-5 for spikes, T-7 as a hypothesis;
     T-4/T-8 subject to decision 3; **hold T-11 until B14** (the round-4 fix of the wheel negative
     controls); keep T-6, T-9, T-10 proposed. Fable: approve T-3, T-5 (spikes), T-7, T-8; T-4 with
     decision 3; T-11 now; keep T-6a–f, T-9, T-10 proposed; confirm 6a.
   - **6a. Checkpoint 0 ISA/IEEE baseline**: confirm that the deferred baseline (the AlphaProof ISA
     model and its IEEE arithmetic taken as T-2, tested by cosim, not re-derived) stands.
   - Mine: **approve T-3, T-4 (with decision 3), T-5 (spike objects), T-7, T-8, and T-11 now; keep
     T-6a–f, T-9, T-10 proposed; confirm the baseline (6a).** T-11's round-4 condition (a green run of
     the corrected, effective wheel controls) is met: runs 50896348953 (`9ceb6d5`) and 50917829897
     (`f093cce`) rejected all three planted inputs with their diagnostics; the round-5 reviews both
     recommend approving T-11 now.
7. **T1 route.** Segment-and-glue over the separate `StepExt` relation, or a patched vendor fork. A
   vendor fork would also require an explicit change to the vendoring rule (`vendor/code-verification`
   is not edited). Astra: conditional segment-and-glue. Fable: segment-and-glue after the two spikes.
   Mine: the same.
8. **Phase 2 budget.** The estimate is at least 5 agent-days with no upper bound until the two
   de-risking spikes are done (§6.1). Astra and Fable: fund the two spikes only, then re-estimate.
   Mine: **fund the two spikes only**, then re-estimate.
9. **Scope hypotheses.** The pinned wheel; single thread, contiguous float32, FPCR = 0, SVE128 with SVE
   enabled, non-streaming, VL = 128, and a separate DEFAULT judgment; inputs with n < 4 outside the
   binary claim. Astra and Fable: approve. Mine: **approve**.
10. **Skeleton v2** (`SkeletonSumTrustedV2`, power form, γ as corollary). Astra: approve v2 and the
    conditional γ; retain `SumT1Trusted`. Fable: approve, retain `SumT1Trusted`. Mine: **approve,
    retaining `SumT1Trusted`**.
11. **The other proposed statements**: bridge (`SpecFAdd32`, `SpecVector`), T2 (`SumTree`,
    `SpecSumTree`), `Schedule.lean` as the versioned L1 model, `CertificateV2.lean`,
    `StatementInputs.lean`.
    - **11a. `VSumT1` and `SveTailBlock`** (trusted-form spike statements): classify as **evidence**
      or as statements to approve. Astra: both as evidence. Fable: evidence. Mine: **evidence**.
    - Astra: approve bridge, generic T2, schedule, certificate and statement inputs. Fable: approve.
      Mine: **approve**; the v1 contract and skeleton and the ProofLib-form spike statements: do not
      approve (superseded or evidence only).
    - **11b. Files pinned in round 4.** Five files received STATUS headers because headline theorems
      depend on their definitions: `Spikes/VSum/Glue.lean` (generic glue lemmas, ProofLib segments →
      `StepReachesExt`), `Spikes/SveTail/PrefixP.lean` (the restricted instruction class keeping SVE
      predicate state), `Spikes/SveTail/Reentry.lean` (composition around the SVE block),
      `Lemmas/SumTreeWitness.lean` (non-vacuity witnesses for T2) and `Skeleton/ConcreteRun.lean`
      (concrete machine states for the skeleton witnesses). Mine: **evidence**, like 11a: hashed so
      that a change is visible, not statements to approve.
    - **11c. Hashed external pins** (`lean-toolchain`, `lake-manifest.json`, `ci/arm/install_torch.sh`
      with the wheel URL and sha256, `kernels/torch_sum/wheel/bytes.sha256`, the vendor gitlink).
      These are pinned inputs, not statements. Mine: **confirm them as the pins of decision 9**; a
      change is a recorded re-pin, reviewed like a statement change.
12. **CI model-binding policy.** Hash plus a rotating sample on every push; full regeneration (12
    shards) whenever the model dependencies differ from every commit whose full regeneration passed
    (round 3; failing closed on every query and enumeration error since round 4, and on a shortened
    dependency list or a wrong chunk set since round 5), weekly, and on
    demand. **Marker protection:** the verified commits are the branches
    `ci-results/model-full-ok-<sha>`, created by CI's `model-full-mark` job; CI ignores a marker whose
    name and target differ, but anyone with push access can create one, so the owner should decide
    whether to protect the pattern (e.g. a ruleset allowing only the workflow to create it). Astra:
    approve the policy after B13; protect marker authority. Fable: accept as implemented. Mine:
    **accept, and protect the marker pattern**; a full run costs about 7 runner-hours (12 shards of
    27–54 min).
13. **Statement gate after approval.** Today it is a tripwire (`--update` regenerates it). Astra:
    approve a protected-ref comparison; the owner controls authority, the agent implements the
    comparator. Fable: a protected ref on approval, **covering the marker refs too**. Mine: **yes,
    one protection policy for the approved-statement ref and the marker pattern.**
    - **Today nothing is protected.** As of 2026-12-22 `main` has no branch protection and the
      repository has no rulesets (GitHub API: `branches/main` reports `protected: false`; `rulesets` is
      empty). So the marker pattern, `main` and any future statement ref can all be written by anyone
      with push access; decisions 12 and 13 only take effect once the owner sets this up.
    - **13a. Unpinned CI tools.** The workflow fetches the elan installer from its `master` branch,
      uses `actions/*@v4` tags rather than commit hashes, installs binutils from apt without a version
      (2.42 observed; `VERSIONS.md` records the observed version, not a pin), and installs pip
      dependencies without hashes. The owner may accept these explicitly as unpinned, or ask for them
      to be pinned (PLAN.md rule 5).

(Round 3's decision 14, the commit-message rule, is dropped: both reviews say it needs no decision;
the rule stays as the fix briefs mandate.)

#### Round-4 recommendations at a glance

| § | Astra | Fable | Mine |
|---|---|---|---|
| 1 | v2.2 with its actual sufficient condition; decide stronger coverage separately | v2.2 | v2.2; 1a: accept coverage for CP1 |
| 2 | freeze `refDepthD` | freeze `refDepthD` | (a) |
| 3 | eventual outcome for CP1; first return in Phase 2 with LR and preservation/confinement; `ret` separately | 3a (i) now, (iii) in Phase 2; 3b, 3c residuals | 3a (i), then (iii) with its hypotheses; 3b, 3c residuals |
| 4 | hold; general `o`, `4 ≤ n < 2^61`; derived 48-bit bound | hold; v2.2 shape; derived bound | hold; derived bound |
| 5 | exact T1, mask `0x15`; defer IOC/OFC | `0x15`; defer | `0x15`; defer |
| 6 | confirm baseline; T-3, T-5, T-7; T-4/T-8 per 3; hold T-11 until B14; T-6, T-9, T-10 proposed | T-3, T-5, T-7, T-8; T-4 with 3; T-11 now; confirm 6a | T-11 now (its round-4 condition is met, see 6); otherwise as both |
| 7 | conditional segment-and-glue | segment-and-glue after the spikes | segment-and-glue |
| 8 | spikes only | spikes only | spikes only |
| 9 | approve | approve | approve |
| 10 | approve; retain `SumT1Trusted` | approve; retain | approve; retain |
| 11 | approve; both spikes as evidence | approve; evidence | approve; evidence |
| 12 | approve after B13; protect markers | accept | accept; protect markers |
| 13 | protected ref | protected ref, covering markers | one protection policy |

## 8. Fable reviews

Review of this pass: `reports/reviews/2026-12-21-fable-cp1-fixes.md`. Verdict: accept with
corrections, no blocker. All five majors and the minors were acted on (§9, last part).

The Phase 1 review is in `reports/reviews/2026-12-21-fable-phase1.md`.

**Verdict:** the proved work is sound, with no vacuity, no hidden weakening and no unsound trusted
definition; T-3 is faithful to the ASL. `VisT1` is not ready for approval, and the Phase 2 estimate is
not evidence-based.

I accepted all of its points. Fixed in this report and TRUSTED.md:
- the data-path count (1.01·10^7) and the below-bar note;
- the lp5 artefacts, now committed: `reports/phase1/hw/conformance_lp5/` holds the torch outputs and
  the model outputs, which are byte-identical;
- the "closed form" wording;
- the §6.1 estimate;
- the approval lists above.

Of the items this review left open, the corrections pass closed: the `subroutineOkExt` unification,
the T-6 split, the missing TRUSTED rows (T-9, T-10, and the `pureMem` notes in T-4), the SVE-tail spike,
10^7 per data-path program plus the missing forms, and the `*out` generalisation (contract v2).

Still open, and carried into Phase 2 (updated in round 3: the wheel bytes sha chain was closed in round 2,
T-11; `depthNZ` is now decision 2):
- a `VisT1V2` witness;
- `depthNZ` (decision 2);
- `FaddV4S_Lane` and `Fadda_Fold` without FPSR;
- `SumTree` unification;
- the bridge zero-sign and IXC/UFC gaps;
- `CheckSVEEnabled` (listed as not modelled in T-3).

## 9. Corrections after the Astra review (CP1_FIXES pass)

The Astra review (`reports/reviews/2026-12-21-astra-checkpoint1.md`) found errors in the Phase 1
deliverables. I checked each finding before acting; **every factual claim I checked was correct**:
- the archived `hardware.txt` of runs 50699988780 and 50705352114 says Neoverse-V3;
- re-running the comparison gives 123,701, not 263;
- the old audit skipped `isInternalDetail` names;
- `depthD` used `levelPower` from `Schedule.lean`;
- `pureMem` is the full syscall table;
- the lp5 corpus has 326,031,569 elements and n up to 33,556,907;
- D(2^31) = 461, from `#eval` in Lean;
- Astra's NaN-sign count is 70,038, reproduced.

Nothing was weakened; v1 statements are kept beside v2.

| Review item | What was wrong | Fix | Evidence |
|---|---|---|---|
| B1 | 263 source-order mismatches reported; the true number is 123,701. The comparator (`zip`) could pass with a truncated file and lumped all NaN differences together | Reports corrected (phase0, l1_model, RESULT.md, LOG). `compare_sum.py` uses `zip_longest`, fails on length or malformed lines, and classes each mismatch as non-NaN, NaN sign, NaN quiet bit or NaN payload. Source order: 14,625 sign only, 109,076 payload (55,413 also sign), 0 quiet, 0 non-NaN. Model output digests (both variants) archived in `tests/conformance/model_digests.txt` | truncation test: exit 1; full run: exit 0 |
| B2 | Experiment failures were swallowed (`echo`, `continue-on-error`). Cosim expectations could go stale. Torch was compared only with itself | `ci/arm_experiments.sh` returns non-zero if any gate fails, and the step is blocking. Expectations record `ci/model_hash.py` of the model's source closure plus the pinned vendor commit, toolchain, lakefile and corpus parameters. `ci/check_model_binding.sh` (Lean job) recomputes the hash, regenerates 4 chunks of every form and program (chunk 0 with the directed cases, the last, and 2 that rotate with the commit) and 20,205 torch.sum cases, and checks the compiled model against the kernel-evaluated witnesses. This is **a recorded hash plus a sample, not full regeneration**: a model change committed with a hand-edited hash line is caught only if a sampled chunk differs. The ARM scripts refuse environment overrides of the corpus size and forms, and the torch gate asserts the auto run used SVE128 on an SVE+BF16 CPU. Torch is compared against the committed Lean output (`model_neonWheel.txt.gz`) | Planted-mismatch run 50779743107 (N2): each targeted gate failed (`reports/phase1/hw/cp1_fixes/plant_run50779743107.txt`; the binding check's own messages, reproduced locally on the planted tree, attribute its failure to the three plants). The plants exercise the gates' wiring; they do not exercise a semantic model change caught by the sample (tested locally, see below) or a stale unsampled chunk (the documented limit). A local semantic plant (FADD .4S lane-2 operands swapped in the model) is caught by both the hash and the chunk-0 sample (`gate_selftest_local.txt`). Reverted in `fc2cbe8` |
| B3 | T-4 said "no syscalls"; the footprint wording was too strong; hypotheses undocumented | T-4 rewritten: full syscall table; no trap instructions in our code (`tools/checks/no_trap_insns.sh`); the post is checked at the first returned state only (**superseded**: that wording was wrong; see §10, B6, and T-4 (ii)); 48-bit address space, signal invariant and unlimited rlimits are part of the trusted hypotheses; `Returned` does not require a `ret`. The v1 docstring is narrowed | TRUSTED.md |
| B4 | The frozen budget depended on mutable `Schedule.lean` | Contract v2: `refDepthD` and its closure live in `SpecV2.lean`, whose import closure excludes `Schedule.lean`; the schedule certifies against it (`scheduleCertifiesV2_neonWheel`) | `contract_v2.md` |
| S1 | The audit skipped internal and private names, did not check `axiom` declarations, accepted any count, and did not check imports | `ci/AxiomAuditLib.lean`: no name exclusion; unapproved `axiom` declarations rejected; `ci/audit_required.txt` headline theorems must exist; every file under `lean/FPLean` must be imported. Lint rejects `axiom` declarations. Fixtures (private theorem, `proof_42`, an `axiom`) must fail, as a CI step | 2,091 theorems, 0 violations; fixtures fail as required |
| S2 | The skeleton's real spec was empty for n ≥ 2^24+1, and "for all n" hid that | Skeleton v2: the power form is primary for every n; γ is a corollary; v2 ⇒ v1; all-zero input admissible at every n | `skeleton_v2.md` |
| S3 | No safety on NaN, ∞ or overflow inputs; −0, −∞ and sNaN results were allowed; FPSR could set any bit | Contract v2: safety for every valid call. Special values: +0 for all-zero input when `*out = +0`, a quiet NaN for any NaN in, the ∞ sign when determined, never an sNaN out. FPSR changes are limited to IOC/OFC/UFC/IXC (`fpAdd_flags_just`). The general initial `*out` comes from the binary (`*out +=`) | `contract_v2.md` §3 |
| S4 | CPU attributions wrong; lp5 count and range wrong; FADDA directed placement and "exact tail" overstated | CPU recorded per run (§3); all results hold on N2 (run 50773983031) and V3 (run 50772885339). lp5 count and range corrected. FADDA generator fixed (version 2: the pair is the first addition). Tail limits stated. Data-path cosim raised to 10^7 per program, with `stp/ldp d`, `ldr/str x` and the integer forms added | `reports/phase1/hw/cp1_fixes/` |
| S5 | SVE state is lost at ProofLib boundaries; the 2–4 day estimate was not credible | Spike: VL is preserved by every step (`stepExt_vlLen`, `StepReachesExt.with_vlLen`); the tail runs as a full-state `StepReachesExt` block (`sveTailBlock`); generic composition with ProofLib on both sides (not yet instantiated on the wheel). **P preservation, asked for in the brief, is not proved** (P is not preserved across an SVC); the block re-derives P0 itself. Estimate revised to ≥ 5 agent-days with an open upper bound (§6.1) | `sve_spike.md` |
| N1 | The report said "mutants m3, M5, M6 satisfy the ℝ contract"; the proofs show less (M5 universal, M6 on its counterexample, m3 only a T1 refutation) | Wording noted here; the kills themselves are unchanged | `Mutation/*.lean` |
| N3 | Astra's bound remark had the wrong direction and slack; D(2^31) was wrong | Corrected: within 2 of the running maxima, slack 51 at n = 4, a *stronger* admissibility hypothesis; D(2^31) = 461, the running maximum 463 | phase0.md, l1_model.md, §5 |
| T-6, T-8 | T-6 bundled five facts, and n = 0 was sent to `row_sum`; two copies of the judgment | T-6a–f, one row per fact, with the BF16 condition and n = 0 via `zero_()`. One `subroutineOkExt` in `Trusted/Judgment.lean`. New rows T-9 (FPCR) and T-10 (compiled models) | TRUSTED.md |

New CI gate `ci/check_statements.sh` covers every `-- STATUS:` file and every `Trusted/*.lean`. It
fails unless `ci/statements.sha256` records the file's current hash, so a statement change is always an
explicit edit. Once statements are approved, a comparator against the approved text replaces this
stand-in.

The model-level "v2 ⇒ v1" (`modelContractV1_of_V2`) gives four of v1 `ModelContract`'s six conjuncts
(accuracy in three forms and special values); coverage and depth are in `ScheduleCertifiesV2`, proved
separately. v1 statement files were edited only to move `subroutineOkExt` out and to narrow one
docstring (no change in meaning).

The gate self-test needed one pushed commit that deliberately fails lint and the audit (`fcade9e`,
reverted at once by `fc2cbe8`). That is an intended exception to "lint and audit pass before every
push"; the brief asks for exactly this demonstration.

### Response to the Fable review of this pass (`reports/reviews/2026-12-21-fable-cp1-fixes.md`)

| Item | Response |
|---|---|
| M1: S2 unfixed in place; stale §6/§7/§8 text | Fixed: §1 rows 3 and 4 state the hypotheses (finite leaves, no overflow, `h·u < 1` for γ; v1 skeleton empty for n ≥ 2^24+1). Stale open lists and the FPSR item were updated, and the decisions renumbered |
| M2: binding weaker than claimed | Reworded to "recorded hash plus a sample". Hardened: `lakefile.toml` and `params.sh` are now hashed; the import parser reads every `import`/`public import` line; 2 extra sample chunks per form and program rotate with the commit; `fp_cosim.sh` refuses `FP_COSIM_N` or forms that differ from the digest header. Full regeneration in CI (about 26 min at 40 jobs, far longer on a 4-core runner) was not adopted |
| M3: self-test attribution | The binding check's own messages on the planted tree are recorded and attribute each failure to its plant. A semantic model change was tested locally and caught (`gate_selftest_local.txt`). The remaining limit (a stale unsampled chunk with a hand-edited hash) is stated |
| M4: no green run on HEAD | Run 50787890097 on `c0607b0` (Neoverse-N2): both jobs green, every gate passed. This commit changes only LOG.md and this report |
| M5: estimate | Now "≥ 5 agent-days, upper bound unknown until the two de-risking spikes"; route (b) is uncosted (§6.1) |
| Minors | Wording fixes: model-level v2 ⇒ v1 is 4 of 6 conjuncts; v1 files edited only cosmetically; P preservation not proved; composition lemmas not yet instantiated. Hardening: the statement gate also covers `approved_axioms.txt` and `audit_required.txt`; a missing required list fails the audit; the torch gate asserts SVE128 for the auto run; `no_trap_insns.sh` runs in the ARM job. Not changed: no kernel re-check yet (planned with `leanchecker`, T-1); `visMaxN` stays 2^61 with the n ≤ 2^46 realisability proved separately |

## 10. Round 2 corrections (`tasks/CP1_FIXES_R2.md`)

Reviews: `reports/reviews/2026-12-21-astra-round2.md` (B5–B7, S6–S12, N4–N6) and
`reports/reviews/2026-12-21-fable-round2-independent.md` (F-1–F-5, N-1–N-10). Where they overlap
the stricter fix was done. No statement changed meaning: the only edits to statement files are
docstrings, a STATUS header on `Trusted/ISAExt.lean` and `Trusted/Judgment.lean`, and moving
`ScheduleCertifiesV2` unchanged into the new statement file `CertificateV2.lean`.

| Item | Finding | Response |
|---|---|---|
| B5 | Scalar gate's `awk` compared hex as numbers (`042570e0` = `00042570`) | `ci/compare_exact.sh`: record count, full-line format, final newline, then `cmp`. Fixtures for both of Astra's mutations, flags, truncation, extra line, malformed line, missing newline (`ci/gate_fixtures/run.sh`, run in the Lean job). The other hex `awk` comparisons now force string comparison |
| B6, F-1 | "First returned state" was wrong | T-4 (ii) and the `Judgment.lean` docstring now say: every path reaches *some* state with the full outcome; returned-looking states failing the post may be passed; zero steps if `x30₀ = entry`. First-return semantics is owner decision 3 (§7) |
| B7, N-3 | Trap scan failed open; `.inst` passed | `no_trap_insns.sh` fails on a missing or failing disassembler, an empty listing, `.inst`/`<unknown>`/`(bad)`, and trap mnemonics; 10 fixtures. Listings are chained to the library bytes (T-11). T-4 says where calls leave the scanned region (`multi_row_sum`, `vectorized_outer_sum`) |
| S6, F-4, F-5 | Certificate unhashed; required theorems checked by name only; names missing | `ScheduleCertifiesV2` moved to `CertificateV2.lean` (hashed). The audit prints every headline theorem's type (`pp.all`); `ci/check_required_types.sh` compares each sha256 with `ci/required_types.sha256` (56 theorems; fixtures: a type weakened to `True`, a missing one). All of F-5's names, the binary implications, v2.1, mutant kills, S10 and the SVE chain are required |
| S7, N-7 | Audit checked theorems only | The audit checks every declaration in `FPLean.*` (2,287 theorems and 861 other declarations, 0 violations). Lint rejects `sorryAx`. Fixture `DefProof.lean` (`def bad : False := sorryAx False false`) fails as required. While planting, the lint was found to miss `set_option … in axiom …`; its axiom pattern now matches anywhere on a code line (fixture added) |
| N-1, N-2 | Lint scope; STATUS header not enforced; `Atoms.lean` unhashed | Lint covers `lean/`, `tests/**/*.lean`, `ci/*.lean`. `check_statements.sh` fails if a `Spec*.lean`/`T1*.lean` (outside `Proofs/`) or `Trusted/*.lean` lacks the header; `Spikes/*/Atoms.lean`, `Spikes/SveTail/Chain.lean` and the audit lists are hashed |
| S8, N-10 | Sampled binding; torch could skip comparison; conditional capability check | Offline corpora moved to `tools/experiments/torch_sum_offline.sh`; the gate takes no options and asserts auto = SVE128 and forced = DEFAULT unconditionally. Full regeneration (12 shards) runs when a model dependency or expectation changed since the previous pushed commit, weekly, and on dispatch (`ci/model_deps_changed.sh`, job `model-binding-full`); the sampled check stays as the fast path and runs in parallel on all cores (3 min locally instead of 18) |
| S9, N-6 | Loose ∞/zero/UFC clauses; no v2 mutant kills | Contract **v2.1** drafted beside v2 (`SpecV2_1.lean`), all proved at model level: +0 for every all-zero input, ∞ sign when every finite input has its sign, FPSR mask `0x15` since `fpAdd32_noUFC` proves UFC is never set; v2.1 ⇒ v2 and T1 ⇒ binary v2.1 proved. Mutant kills for v2 (−0 on zeros, sNaN out, −∞ for `[+∞,0,0,0]`) and for v2.1 (`contract_v2.md` §7–§8). Choice is owner decision 1 |
| S10 | Depth-3 suggestion fails for general `o` | Removed from `contract_v2.md`; the counterexample is a theorem (`s10_not_depth3`, model result `0x3F800004`), and the frozen budget holds there (`s10_frozen_budget`) |
| S11 | No wheel → bytes link; T-10 overclaimed; T-6d | New row T-11 and `tools/checks/wheel_bytes.py` (ARM job, every push): pip installs the wheel by URL with sha256; installed `libtorch_cpu.so` sha256; all 2,757 listed words equal the library bytes; function byte hashes; a negative control. T-10 now names only the two torch witnesses; T-6d says n ≥ 1 |
| S12 | P preservation for a restricted prefix; a concrete chain | Proved (`sve_spike.md` §6): `stepExt_sve_of_restricted`, `RReachesExt.with_sve`, `StepReachesExt.with_sve_of_restricted`; `sve_chain` composes a 9-word real prefix (with FADD .4S), the tail block and a ProofLib suffix over 17 real words. Open: the remainder bound comes in as a hypothesis, and the prefix is not yet a ProofLib segment |
| S4, F-3, N1, N3, N4, N5, F-2, N6 | Stale or overstated text | CPU per run in `phase0.md`, `LOG.md`, `Trusted/README.md`; 1,022,984 cases with n ≤ 200; the 5,000 FADDA directed cases with no active lane; `0x73800000` is one full ulp (the exact overflow tie is not a directed value); `x + ±0 = x` qualified (finite nonzero x); v1 Astra-bound docstring corrected; "every one listed is proved" corrected; T-6(c) → T-6f; `contract_v2.md` "v1 unchanged", obsolete import/hash instructions and `.lake/work` citations; withdrawn estimate in `sve_spike.md` |
| N-4, N-5, N-9 | No whole-kernel flags evidence; no `VisContractV2` witness, `code` unpinned; skeleton admissibility outside | Phase 2 obligations, unchanged; N-9 accepted as the review suggests |
| N-8 | Reviewer names in commit subjects | From round 2 on, commit messages name no reviewer; existing commits left alone |
| Brief item 5 | Rattle | `reports/phase0/novelty.md`: new Rattle section; §2 and §4 updated (vector FP at machine level is no longer distinctive alone; post hoc on an unmodified AArch64/SVE binary is). TRUSTED.md adopts the CLAIM.md practice: "Main limits" and a per-row tested / CPUs / never-tested table |
| Brief item 6 | Owner decisions | §7 rewritten as one numbered list of 14 decisions with options and both reviews' recommendations |

**Gate self-test, round 2** (`reports/phase1/hw/cp1_fixes_r2/gate_selftest.txt`). One commit (`5117548`)
planted 13 mismatches, one per gate: lint, audit, statements, headline types, audit fixtures, gate
fixtures, ARM trap scan, scalar compare (Astra's `61e55830 → 61e55831`), FP and program digests, the
committed torch output, the wheel byte hashes and the torch capability. It was reverted in the next
commit (`21e161a`). In CI run 50809777974 (ARM on Neoverse-V3) every ARM gate failed for its plant,
and every Lean-job gate step failed. The full-regeneration shards failed too, because each shard
checks the committed torch output. The Lean logs need authentication, so attribution was reproduced
locally on the planted tree: each Lean gate fails for its own plant. Not planted: the build itself.

**CI runs, round 2:**

| Run | Commit | ARM CPU | Result |
|---|---|---|---|
| 50809640207 | `1f9676e` (gates, v2.1, text) | Neoverse-N2 | all green, including the 12-shard full regeneration |
| 50809777974 | `5117548` (plant) | Neoverse-V3 | every gate fails, as required |
| 50809788925 | `21e161a` (revert) | Neoverse-V3 | Lean and ARM green; full regeneration green (12 shards) |
| 50810176790 | `c1d69af` (SVE chain) | Neoverse-N2 | all green; full regeneration skipped (no model dependency changed) |
| 50830272336 | `78a1f30` (self-test record, costs) on `vm/work` | Neoverse-N2 | all green; full regeneration skipped |
| 50837011566 | `78a1f30` on `main` | Neoverse-N2 | all green, including the 12-shard full regeneration |

The local full regeneration (`ci/check_model_binding.sh --full 0 1`, 1,800 chunks and all 1,045,293
torch cases) also passed on the VM.

## 11. Round 3 corrections (`tasks/CP1_FIXES_R3.md`)

Reviews: `reports/reviews/2026-12-21-astra-round3.md` (B8–B12, S13–S15, notes) and
`reports/reviews/2026-12-21-fable-round3-independent.md` (R3-1 … R3-5).

| Item | Finding | Response |
|---|---|---|
| B8, R3-1 | "First returned state" survived in §2 T-4, §9 B3 and the `VisContract` docstring | §2 T-4 row and the docstring (`TorchSum/Spec.lean`) now say the post constrains the *reached* state (eventual outcome, possibly zero steps); the §9 row is marked superseded. Repository grep: no other occurrence outside reviews, briefs and the vendor. Statement hashes updated (meaning unchanged) |
| B9, R3-3 | Trap scan read mnemonic text: `d4000001 .word 0xd4000001` and `d4000001 nop` passed; scanned listings, not the bytes | `tools/checks/scan_words.py` decides from the **words**: exception-generating class (`0xd4xxxxxx`: svc, hvc, smc, brk, hlt, dcps, tcancel), UDF (`0x0000xxxx`), and words the disassembler cannot decode (it disassembles the raw words and must print exactly one matching line per word). On the ARM runner it scans every word of every manifest range read from the installed `libtorch_cpu.so`, plus every word of the spike objects' executable sections. Fails closed on any error. 18 trap fixtures, including both of the review's |
| B9 | `wheel_bytes.py` accepted a missing listing; unpinned torch installed before the gates | The manifest `kernels/torch_sum/wheel/bytes.sha256` now records each listing's name and address range; the set of listings must equal it, each listing must cover exactly its range. `ci/arm/install_torch.sh` installs the pinned wheel (URL + sha256) once into a fresh venv before the probe and every gate; the conformance gate installs nothing and refuses to run outside the venv. Three negative controls (changed word, missing listing, extra listing) |
| B10, R3-2 | Full regeneration decided against `github.event.before`; errors and multiline imports failed open; workers lost exit statuses | `ci/model_deps_changed.sh` prints `false` only if some commit whose full regeneration **passed** (marker branches `ci-results/model-full-ok-<sha>`, pushed by the new `model-full-mark` job only after all 12 shards passed) has identical dependencies; any error → `true`. Dependencies now include `ci.yml` and the binding scripts. `model_hash.py` treats every identifier in the import header (comments removed) as a module, so multiline imports are covered; unterminated comments fail. Workers run `set -euo pipefail` and check each generator and model run explicitly. Fixtures for all of these |
| R3-4 | Printed types could be elided | `pp.maxSteps` raised; a `⋯` in any printed headline type fails the audit. None today; the 56 earlier types hash exactly as before |
| B11, R3-5 | Headline statements depended on unhashed definitions (`NoUFC`, the SVE prefix class, witness inputs) | `NoUFC`, `wZeros`, `wSNaN`, `wMax`, `wNegZeros`, `wInf`, `s10b`, `s10x` moved unchanged (same names and namespace) into `Kernels/TorchSum/StatementInputs.lean` (STATUS-headed, hashed). Spike glue files that headline statements depend on are hashed via `ci/pinned_files.txt` (`Spikes/VSum/Glue`, `Spikes/SveTail/PrefixP`, `Spikes/SveTail/Reentry`, `Lemmas/SumTreeWitness`, `Skeleton/ConcreteRun`). **New audit check:** the closure of every headline statement (types, definition bodies, constructors; not proofs) must use only FPLean constants from files recorded in `ci/statements.sha256` (739 constants today); fixture `UnpinnedDef.lean`. Header rule narrowed: every `Spec*.lean`/`T1*.lean` anywhere, except the three proof files named in `ci/header_exempt.txt`. Required theorems: the v2.1 wrappers, `v2_allows_negZero_negO` and the v2.2 theorems (77 total) |
| S13 | v2.1 leaves the ∞ sign open for `o = +0`, `x = [+∞, maxFinite, −1, +0]` | **Contract v2.2** (`SpecV2_2.lean`, PROPOSED, beside v2.1, which is unchanged): `InfSignPost`, the ∞ sign whenever the budget-scaled opposite-sign finite parts pass the no-overflow test (a sufficient condition). Proved at the model level for every Neon-family variant (including `neonWheel`) and every `o` on nonempty calls (corrected in round 4: not every variant, and the condition is sufficient, not necessary) (`accSum_infSign`, via a new `roundRNE32_mono`), v2.2 ⇒ v2.1, T1 ⇒ binary v2.2, and the review's case decided (`v2_2_kills_negInf_astra`, `v2_1_allows_negInf_astra`, `astraX_eval`). No open obligation (`contract_v2.md` §9). Owner decision 1(c) |
| B12 | Four false TRUSTED claims | Corrected: FADDA directed pairs (5,000 cases with no active lane perform no addition); FPSR is cleared in instruction cosim only, never in whole-kernel conformance; `sve128`/`sve256` requests, the default 4 threads and `set_flush_denormal` *were* probed (once, N2, not gated); two FADDA encodings executed. The evidence table now separates instruction cosim, dispatch probes and whole-kernel conformance |
| S14, notes | Stale text | Audit counts (§0), T-10 two-witness limit, T-11 row in §2, wheel chain closed and `depthNZ` = decision 2 (§8), `contract_v2.md` (certificate file, root imports), `sve_spike.md` (`Chain.lean` hashed), `SpecV2_1.lean` ("believed", not "true"), `SpecialV2_1.lean` (`posZ`: at least one zero node) |
| S15 | Rattle overstated | `novelty.md`: Rattle's rounding example is not bit-exact on NaN (`Gives` requires only a NaN); its termination is conditional (total `main`, no starvation, resources) and the ray tracer's convergence needs "ordinary" scenes; our flagship binary T1 is a target, not a result. Checked against the files at `3237c14` |
| Notes | Lint missed multiline and Unicode-named axioms | `ci/lint_axioms.py`: comments and strings removed, `axiom` followed by any name on the same or a later line; fixtures for multiline, Unicode, «guillemets», `… in` on the previous line, and a clean control |
| §7 | Decision list | Rewritten (§7): option 2(c) deleted; 3 split into 3a/3b/3c with the entry-hypothesis option and an LR-entry policy; the FPSR mask moved to 4 and 5; 4a (48-bit bound) and 5a (IOC/OFC) added; 6a (Checkpoint 0 baseline); 11a (`VSumT1`, `SveTailBlock`); the v2.2 choice; T-11 held; both reviews' round-3 recommendations and a summary table. The claim that all fixable work was done is removed |

**Gate self-test, round 3** (`reports/phase1/hw/cp1_fixes_r3/gate_selftest.txt`). The plant commit
`ac7a8df` contained four plants:
- a stale FP digest chunk outside the fast sample (`fadd_4s` chunk 57);
- a required theorem whose statement uses an unhashed definition;
- a removed wheel listing;
- a multiline, Unicode-named axiom.

It was reverted in `60dcf4b`. In run 50864202601 (N2):
- the fast binding sample **passed**, and full-regeneration shard 9 **failed** on chunk 57, as did
  the hardware `fp_cosim` gate;
- the conformance gate failed on the missing listing;
- the Lean build, audit, types, gate fixtures, lint and statements steps failed.

Each attribution was reproduced locally. The new fixtures run on every push.

**CI runs, round 3:**

| Run | Commit | ARM CPU | Result |
|---|---|---|---|
| 50841273453 | `21466b7` (gates, pins, v2.2) | Neoverse-N2 | ARM green; full regeneration green (12 shards; marker written); the Lean job's new disassembler install failed (no `apt-get update`), so the gate fixtures failed closed. Fixed in `be8fcfd` |
| 50854311414 | `2f7eb54` (install fix, reports) | Neoverse-V3 | all green, including the full regeneration (marker written); library ranges scanned by word on the runner |
| 50864202601 | `ac7a8df` (plant) | Neoverse-N2 | every planted gate fails, as required; the fast sample passes, shard 9 fails |
| 50874609715 | `60dcf4b` (revert) | Neoverse-N2 | all green; full regeneration skipped (dependencies equal the verified `2f7eb54`) |
| 50883765961 | `8288da0` (self-test record, costs) on `vm/work` | Neoverse-N2 | all green; full regeneration skipped |
| 50892729892 | `8288da0` on `main` | Neoverse-N2 | all green; full regeneration skipped |

## 12. Round 4 corrections (`tasks/CP1_FIXES_R4.md`)

Reviews: `reports/reviews/2026-12-21-astra-round4.md` (B13–B15, should-fix, notes) and
`reports/reviews/2026-12-21-fable-round4-independent.md` (N1–N11). Gate defects and text only; one
new proof file, `Kernels/TorchSum/Proofs/ContractV2_2Scope.lean`, with five named theorems, four of
them newly required headline theorems (`v2_2_allows_negInf_negMax`, `negMax_eval`,
`fpsrExcMask_v2_eq`, `fpsrExcMask_v2_1_eq`; 77 → 81), makes the corrected text checkable.

| Item | Finding | Response |
|---|---|---|
| B13 | Full-regeneration selection failed open: one failing dependency query was hidden by `files=$(deps) \|\| …` and a length heuristic; `import\nLean` was not parsed; a shortened chunk enumeration went unnoticed | `ci/model_deps_changed.sh` runs every dependency query, existence check and diff as its own command with its status checked (no length heuristic). `ci/model_hash.py` parses the header by Lean's grammar with any whitespace between tokens (`import\nLean` works), and fails on `«`, any non-ASCII token or an `import` without a name in the header; the three model hashes are unchanged. `ci/check_model_binding.sh` checks each name's chunk query status and the enumerated count against an independently computed expectation (full mode: arithmetic per shard; sample mode: chunk 0 and the last chunk present, at most 4), and stops before running any chunk if enumeration fails. Fixtures: one failing query, one empty query, a marker whose name and target differ, a failing and a shortened `seq`, a shortened sample, a bare-newline import, a guillemet import |
| B14 | The three wheel negative controls were vacuous (`neg` ran its label as the command) | `ci/arm/neg_control.sh NAME REGEX CMD…`: holds only if CMD exits nonzero **and** prints the expected diagnostic. Fixtures: a checker that is `true`, `false`, the label itself, or prints another diagnostic is reported as a FAIL. `TRUSTED.md` T-11 and the round-3 self-test record now say the round-3 controls were vacuous (the manifest check itself was effective: the round-3 plant's missing listing failed the real gate) |
| B15.1 | FPSR mask stated as `0x19` | It is `0x15` (`IOC 0x01 | OFC 0x04 | IXC 0x10`); `0x19` would allow UFC and forbid OFC. Corrected in §7, `contract_v2.md` and the `SpecV2_1.lean` docstrings (meaning unchanged: the definitions use the named vendor flags; no hashed statement or definition used the literal `0x19`). New theorems pin the values: `fpsrExcMask_v2_eq` (`0x1D`), `fpsrExcMask_v2_1_eq` (`0x15`) |
| B15.2 | v2.2's ∞ clause described as deciding every case where opposite-sign overflow is impossible | Described as a proved **sufficient** condition. The review's counterexample is now a theorem: on `o = +0`, `x = [+∞, −maxFinite, +0, +0]` v2.2 accepts `−∞` (`v2_2_allows_negInf_negMax`) while the model returns `+∞` (`negMax_eval`; `Proofs/ContractV2_2Scope.lean`). A stronger clause is owner decision 1a |
| B15.3, N2 | "Every variant" | "Every Neon-family variant (`IsNeonFamily`, including `neonWheel`)"; general `o` for nonempty calls; the model contract fixes `o = +0` |
| Should-fix | Trap decoder accepted a `.word` decode and a word with no mnemonic (mock disassembler) | `aarch64_words.classify` requires a mnemonic after the word and rejects any `.`-directive (`.word/.long/.byte/.short/.hword/.inst`); fixtures with mock disassemblers |
| Should-fix, N3 | Lint escapes: `axiom«x y»`, `axiom«foo»`, an axiom after `r#"…"#` or after `'\"'` | `ci/lint_axioms.py` matches `axiom«…»` without a space and removes raw strings and char literals before scanning; fixtures for all four (the old lint missed all four) and a clean control. **Scope (round 5):** the axiom lint is a best-effort lexical defence for files the audit does not load (`tests/`, `ci/*.lean`); for `FPLean.*` the build-time axiom audit is authoritative (it rejects every `axiom` declaration whatever its spelling). Known residual lexical escapes, not patched further: `s!"{'"'}"` (a quote inside an interpolation), a quote inside a guillemet name (`«a"b»`), and `def «"» := 0` before an `axiom` (the quote inside the escaped identifier opens a supposed string) |
| Should-fix | Five pinned files lacked STATUS headers | Headers added (`Spikes/VSum/Glue`, `Spikes/SveTail/PrefixP`, `Spikes/SveTail/Reentry`, `Lemmas/SumTreeWitness`, `Skeleton/ConcreteRun`); `check_statements.sh` now requires the header on every pinned file |
| N5 | External pins outside the tripwire | `ci/statements.sha256` now also records `lean-toolchain`, `lake-manifest.json`, `ci/arm/install_torch.sh` (wheel URL and sha256), `kernels/torch_sum/wheel/bytes.sha256`, and the vendor gitlink (as its commit id) |
| Should-fix | Marker provenance | A marker `ci-results/model-full-ok-<sha>` is used only if its target equals `<sha>` (`--markers`; fixture). Who can create markers is documented in the script and in §7 decision 12 (the CI job, but also anyone with push access); protecting the pattern is an owner decision |
| §7 | Mask, ∞ coverage, first-return prerequisites, marker protection, decision 14 | §7 rewritten: mask `0x15`; 1a (stronger ∞ coverage) separate from approving v2.2; 3a(iii) lists the vendor lemmas (`subroutine_ok_stepsUntil_of_sentinel_lr_proof`, `steps_to_stepsUntil_subroutineStop`) and their prerequisites (non-executable LR, executable-image coverage, well-formed image, permission preservation via no `svc`/`msr tpidr`); `ret` is a transition property (3c); marker protection in 12 and 13; decision 14 dropped; round-4 recommendations and table |
| Notes, N1, N6, N7, N9, N10 | Stale text | "Not yet wired in" paragraph deleted (`contract_v2.md`); `check_model_binding.sh` header comment; §7 cross-references now `contract_v2.md` §5; R3-2/R3-3 labels in §11 swapped back; `posZ` comment (at least one zero node) in `SpecialV2_1.lean` and `contract_v2.md`; Rattle: flagship wording is now a target, and the ray tracer's termination condition (caller holds no locks; code: `lock_limit`) is separated from the convergence conditions (checked at `3237c14`); `VERSIONS.md` (generated by `tools/versions.sh`) lists the wheel URL, wheel and library sha256, the listing manifest and the binutils version; the `8288da0` runs are in §11 |
| N11 | `Expr.proj` not walked by the pin check | No change needed; the finding was mistaken and is **retracted** (round 5). `Expr.getUsedConstants` visits the structure name of a primitive projection (`Lean/Util/FoldConsts.lean`, `.proj typeName _ b => visit b (← visitConst typeName acc)`, Lean v4.36.0), so the pin check follows it |

**Gate self-test, round 4** (`reports/phase1/hw/cp1_fixes_r4/gate_selftest.txt`). Plant `a5a0712`,
reverted in `bea3c70`. It planted five failures:
- a bare-newline import in a model source, which the new parser follows, so the model hash changes;
- a `wheel_bytes.py` regression that no longer reports a missing listing;
- a guillemet axiom without a space;
- a pinned file without its STATUS header;
- an unrecorded change to the wheel pin.

In run 50906904484 (N2):
- the fast binding and all 12 shards failed on the model hash;
- lint and statements failed;
- the real wheel check passed while the missing-listing control reported the regression.

The regressed checker still exited nonzero, so only the new diagnostic requirement caught it. Each
attribution was reproduced locally. Changes that can only be planted by editing the gate or the
runner (single query failures, marker mismatch, shortened enumeration, decoder directives,
vacuous-control cases) are covered by fixtures on every push.

**CI runs, round 4:**

| Run | Commit | ARM CPU | Result |
|---|---|---|---|
| 50894496741 | `b2bb3f2` (round-4 brief, fast-forward) | – | all green |
| 50896348953 | `9ceb6d5` (round-4 fixes) | Neoverse-N2 | all green, including the full regeneration (marker written); the three wheel controls rejected with their diagnostics |
| 50906904484 | `a5a0712` (plant) | Neoverse-N2 | every planted gate fails, as required |
| 50911538598 | `bea3c70` (revert) | Neoverse-N2 | all green; full regeneration skipped (dependencies equal the verified `9ceb6d5`) |
| 50917829897 | `f093cce` (self-test record, costs) on `vm/work` | Neoverse-N2 | all green; full regeneration skipped |
| 50927827499 | `f093cce` on `main` | Neoverse-N2 | all green; full regeneration skipped |

## 13. Round 5 corrections (`tasks/CP1_FIXES_R5.md`)

Reviews: `reports/reviews/2026-12-22-astra-round5.md` (B16, should-fix, notes) and
`reports/reviews/2026-12-22-fable-round5-independent.md` (notes 1–9). Gates and text only; no proof
work, no statement changed.

| Item | Finding | Response |
|---|---|---|
| B16 | `mapfile -t files < <(sort -u "$tmp")` lost `sort`'s exit status; a `sort` printing part of the list (exit 3 or 0) gave `false` on real history (`2f7eb54 → ac7a8df`, `9ceb6d5 → a5a0712`) | `ci/model_deps_changed.sh` no longer sorts (duplicate paths are harmless to `git diff`). Each query's output and the fixed list are recorded with shell builtins while counting entries; the list is read back with a checked `mapfile`, and both the entries read back and `wc -l` of the recorded file (its status checked) must equal the recorded count, else full regeneration. Fixtures (each also checks the stated reason): a query that prints part of its list and exits 3; a `wc` that prints a count and exits 3; a `wc` that counts a truncated list with exit 0; and the review's reproduction, a verified commit (built in a scratch object directory) whose only dependency difference from HEAD is one committed digest, with a `sort` that prints ten paths and exits 3, or 0, first in `PATH`. Against the round-4 script the last four fail as required (it returned `false`) |
| Should-fix, note 2 | Chunk enumeration checked by count only (chunk 57 replaced by a second 45 accepted) | `ci/check_model_binding.sh`: in full mode each name's chunk list must equal the arithmetic progression `K, K+M, …` below its chunk count, computed in the script; in sample mode no chunk may repeat. Fixture: the review's duplicate-plus-drop for shard 9 of 12 (count still 8), which the round-4 script accepted and ran |
| Note 3 | A hash mismatch printed "job enumeration failed" | Enumeration failures and hash mismatches are tracked separately; a mismatch stops with "a recorded model hash differs from the current model (above); no chunk was run" |
| Notes 4, 5 | `must_fail` accepted any nonzero exit; `ci.yml` ran the full regeneration only on `== 'true'` | `must_fail NAME DIAG CMD…` requires the expected diagnostic too (every fixture now names one); `model-binding-full` runs on `!= 'false'` |
| Note 1 | Residual lint escapes | The lint is stated to be best-effort lexical defence for `tests/` and `ci/*.lean`, the audit authoritative for `FPLean.*`; the three known escapes are listed in §12 (row N3). The lexer is not patched further |
| N11 | Retracted | §12 and `LOG.md`: `getUsedConstants` visits `.proj`; no limitation |
| Counts, attribution | Stale counts | summary at the top (2,329 theorems, 81 headline types, 48 recorded files at `f093cce`); §12 header (one proof file, five theorems, four newly required); `TRUSTED.md` T-11 status |
| §7 | 3a(iii), 6, 11, 12/13 | 3a(iii) lists `ElfCodeLoaded img s0.mem`, `Returned` and an existing `Steps` run, and says `VisCodeAt` does not establish full ELF loading; 6: T-11's condition met; 11b/11c classify the five round-4 headed files (evidence) and the hashed external pins (pins of decision 9); 12/13: nothing is protected today, and 13a lists the unpinned CI tools |
| Note 9 | "No addition can overflow downwards" | Marked "argued, not proved" in `Proofs/ContractV2_2Scope.lean`, §7 1a and `contract_v2.md` §9. The same sentence in the docstring of the hashed statement file `SpecV2_2.lean` is left as it is, so that no hashed file changes |

No plant commit this round: the B16 and membership regressions are fixtures that run on every push.

**CI runs, round 5:**

| Run | Commit | ARM CPU | Result |
|---|---|---|---|
| 50932670595 | `9d07fb3` (round-5 fixes) on `vm/work` | Neoverse-N2 | all green, including the full regeneration (all 12 shards; marker written); the new gate fixtures pass |

The head commit (this record and the costs) changes no model dependency, so its run skips the full
regeneration (dependencies equal the verified `9d07fb3`).

## 14. Decisions applied (Checkpoint 1, `tasks/CP1_APPLY_DECISIONS.md`)

The owner's decisions (`reports/decisions/2026-12-22-checkpoint1.md`) were turned into repository state;
no statement's meaning changed and no proof was touched.

- **Approval manifest** `ci/approved_statements.txt`: 181 declarations, grouped by decision (1: v2.2 and
  everything it is stated in terms of; 2: `refDepthD` and its closure; 6: T-3 and T-8 trusted files;
  10: skeleton v2, `SumT1Trusted` and the skeleton definitions they use; 11: bridge, T2, schedule,
  certificate, statement inputs). The list was computed in Lean (roots plus the transitive closure of
  their FPLean dependencies), not typed by hand. It also names the 16 files compared with the approved ref
  and the 22 headline theorems whose statements use only approved vocabulary. Left **open**:
  `Spikes/Sum/SpecModel.lean` (`sumModel`, `sumFlags`, `sumStep`, `floatBytes`), which `SumT1Trusted` is
  stated in terms of; it is compared, not approved.
- **STATUS headers**, line 1 only (`git diff -U0` shows only `@@ -1 +1 @@` hunks;
  `ci/required_types.sha256` byte-identical): APPROVED (10 files), PARTLY APPROVED (`SpecV2`, `SpecV2_1`,
  `SpecV2_2`, `Skeleton/SpecReal`, `Skeleton/SpecTrusted`), SUPERSEDED (`Kernels/TorchSum/Spec.lean` by
  v2.2, `Skeleton/Spec.lean` by skeleton v2, the four ProofLib-form spike specs), EVIDENCE (`VSum/Spec`,
  `VSum/SpecModel`, `SveTail/Spec`, and the five round-4 headed files), PROPOSED (`T1V2.lean`, the binary
  T1 target; `Spikes/Sum/SpecModel.lean`, open). `ci/check_statements.sh` accepts exactly these five
  forms and requires every file claiming approval to be compared by the manifest.
- **Comparator** `ci/check_approved.sh`, separate CI job `approved-statements`: reads the manifest from
  `refs/heads/approved/cp1`, compares the listed files (blob ids) and theorem-type lines with HEAD, fails
  if HEAD's manifest drops an entry, and fails closed on a missing ref, a failed fetch or any error.
  Fixtures: missing ref, unreachable remote, failed fetch, a changed approved file, a manifest shrunk at
  HEAD (reported, and the ref's longer list still used), a changed theorem type; control: ref = HEAD.
  The orchestrator creates `approved/cp1`; until then the job fails for the missing ref only.
- **Markers off git refs** (decision 12): `model-full-mark` uploads an artifact `model-full-ok-<sha>`
  (`permissions: {}`; `contents: write` dropped); `model-deps` (`actions: read`) lists artifacts with
  `ci/model_markers.py` (paginated; accepts only name sha = run head sha, a `push` run of this
  repository's `.github/workflows/ci.yml`, not from a fork, not expired; any API error fails closed) and
  passes them to `ci/model_deps_changed.sh --verified`. The marker branches are no longer read (left in
  place). Fixtures against a local mock of the Actions API: valid, paginated, empty, name/sha mismatch,
  other workflow, `pull_request` run, fork, expired, HTTP 500, non-JSON, short pagination, no token.
  Residual (TRUSTED.md, "Main limits"): whoever can edit `ci.yml` controls the token.
- **TRUSTED.md**: T-3, T-4 (under decision 3), T-5 (spike objects), T-7, T-8, T-11 APPROVED (CP1); T-2
  confirmed as the CP0 baseline (6a); T-6a–f, T-9, T-10 still proposed. New sections: "Claim qualifiers"
  (the standard paragraph for 3a(i), 3b, 3c, referred to from README, §1 above and `contract_v2.md`) and
  the Phase 2 first-return target 3a(iii) with its entry hypotheses.
- **Model hashes.** `ci/model_hash.py` hashes the raw bytes of each model's source closure, so the line-1
  header changes moved the three recorded model hashes (`tests/fp_cosim/digests.txt`,
  `prog_digests.txt`, `tests/conformance/model_digests.txt`). With line 1 restored to `PROPOSED` the
  recomputed hashes equal the recorded ones exactly (checked in a scratch worktree), so only the three hash
  lines were updated, no digest. This push changes model dependencies, so CI runs the full 12-shard
  regeneration, which re-checks every committed digest against the rebuilt models.

## 15. Decisions applied, part 2 (`tasks/CP1_APPLY_DECISIONS_2.md`)

The orchestrator's resolutions of the six classification questions (end of
`reports/decisions/2026-12-22-checkpoint1.md`) were applied, and the mixed statement files were split so
that every file the comparator compares is wholly approved. No statement's meaning changed.

- **Statuses.** `Spikes/Sum/SpecModel.lean` is approved (decision 10 vocabulary); `astraX` is evidence;
  `fpsrExcMask`, `FpsrPost`, `VL128`, `VisCodeAt` stay proposed. Manifest recomputed in Lean: **185
  approved declarations in 16 compared files, 22 compared theorem types.**
- **Split** (declarations moved unchanged: same names, namespaces, bodies and docstrings):

  | From | Moved to | Status | Declarations |
  |---|---|---|---|
  | `SpecV2.lean` | `SpecV2Superseded.lean` | SUPERSEDED (by v2.2) | `V2.SpecialPost`, `V2.SumPost`, `V2.TorchSumContractV2` |
  | `SpecV2_1.lean` | `SpecV2Superseded.lean` | SUPERSEDED (by v2.2) | `V2_1.TorchSumContractV2_1` |
  | `SpecV2.lean` | `SpecV2Binary.lean` | PROPOSED | `V2.fpsrExcMask`, `FpsrPost`, `visMaxN`, `visStackSVE128`, `visStackDEFAULT`, `VisCodeAt`, `floatBytes`, `visPre`, `visPost`, `visSpec`, `visContractPost`, `VisContractWith`, `VL128`, `VisContractV2_SVE128`, `VisContractV2_DEFAULT` |
  | `SpecV2_1.lean` | `SpecV2_1Binary.lean` | PROPOSED | `V2_1.fpsrExcMask`, `FpsrPost`, `visContractPost`, `VisContractWith`, `VisContractV2_1_SVE128`, `VisContractV2_1_DEFAULT` |
  | `SpecV2_2.lean` | `SpecV2_2Binary.lean` | PROPOSED | `V2_2.visContractPost`, `VisContractWith`, `VisContractV2_2_SVE128`, `VisContractV2_2_DEFAULT` |
  | `SpecV2_2.lean` | `SpecV2_2Examples.lean` | EVIDENCE | `V2_2.astraX` |
  | `Skeleton/SpecReal.lean` | `Skeleton/SpecRealV1.lean` | SUPERSEDED (by skeleton v2) | `Skeleton.SumAdmissible` |
  | `Skeleton/SpecTrusted.lean` | `Skeleton/SpecTrustedV1.lean` | SUPERSEDED (by skeleton v2) | `Skeleton.SkeletonSumTrusted` |

  `V2.xsFun` (approved) stays in `SpecV2.lean`. Importers that use moved declarations import the new
  files; `FPLean.lean` imports all of them.
- **Meaning unchanged.** `ci/required_types.sha256` byte-identical; audit green with the same counts
  (2,329 theorems, 875 other declarations, 739 closure constants, 0 violations); all 81 headline types
  as recorded; and for each of the 32 moved declarations the `pp.all` printed type and value are equal
  before and after (sha256 table in `LOG.md`).
- **Header forms.** PARTLY APPROVED is retired; `ci/check_statements.sh` accepts APPROVED, EVIDENCE,
  SUPERSEDED and PROPOSED, and requires the APPROVED files to be exactly the compared files.
- **New check** `ci/ApprovedDeclsCheck.lean` (lean_lib `ApprovedDeclsCheck`, run by
  `ci/approved_decls_check.sh` in the CI `lean` job): fails if a compared file defines a declaration
  that is not a listed `decl` (compiler-generated auxiliaries and constructors of listed inductives
  excepted), if a listed `decl` does not exist or lies outside the compared files. Fixtures: a mixed
  file added to the manifest, a nonexistent `decl`, a `decl` outside the compared files, an approved
  declaration dropped from the list.
- **Model hashes.** The new lean_lib entry changed `lakefile.toml`, which every model hash covers; with
  the previous `lakefile.toml` the recomputed hashes equal the recorded ones exactly, so only the three
  hash lines were updated, and the full regeneration this push triggers re-checks every digest.

