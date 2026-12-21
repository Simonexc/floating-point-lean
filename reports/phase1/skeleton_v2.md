# Walking skeleton v2: power-form bound as the primary guarantee

Status: **PROPOSED (not approved)**. Addresses CP1 review item S2 (`reports/reviews/2026-12-21-astra-checkpoint1.md`) and part of item 5 of `tasks/CP1_FIXES.md`. v1 is unchanged.

## v1 vs v2

Both are stated with the trusted judgment `Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs Q)`. They share the same 28 code bytes, `sumPre`, buffer-unchanged post, `EntryOk`, flags clause `FPSR = FPSR₀ ||| sumFlags xs`, and the termination, no-fault, ABI and frame guarantees. They differ only in admissibility and in the real-number part of `Q`. Here `u = 2^-24`, `n = xs.length` and `T = 2^128 − 2^103`.

| | v1 `SkeletonSumTrusted` (`Skeleton/SpecTrusted.lean`) | v2 `SkeletonSumTrustedV2` (`Skeleton/SpecTrustedV2.lean`) |
|---|---|---|
| admissibility | `SumAdmissible`: all finite ∧ `(1+u)^(n-1)·Σ\|xᵢ\| < T` ∧ **`(n-1)·u < 1`** | `SumAdmissibleV2`: all finite ∧ `(1+u)^(n-1)·Σ\|xᵢ\| < T` |
| result | `r` finite, `\|r − Σxᵢ\| ≤ γ_{n-1}·Σ\|xᵢ\|` | `r` finite, `\|r − Σxᵢ\| ≤ ((1+u)^(n-1) − 1)·Σ\|xᵢ\|` |
| domain at `n ≥ 2^24+1` | **empty** (`v1_admissible_empty`) | non-empty (e.g. all zeros, `zeros_admissible_v2`) |

The γ form is a separate, conditional corollary. `SkeletonSumTrustedV2Gamma` assumes `SumAdmissibleV2 xs` and `(n-1)·u < 1` and gives the v1 post `sumRealPost`.

**Why.** The `(n-1)·u < 1` conjunct is needed only to define and bound γ. The power-form fold bound (`foldl_fadd32_error_of_bound`, `Lemmas/SumTreeProofs.lean`) needs only two things: finite inputs, and no partial sum overflowing. The real-number sufficient condition `(1+u)^(n-1)·Σ|xᵢ| < T` guarantees the second. Because v1 kept the conjunct, its "for all n" statement had an empty domain at every `n ≥ 16,777,217`.

We kept the real-number sufficient no-overflow condition so that the spec stays free of the implementation model. A strictly weaker hypothesis would be the exact one, "every partial sum `foldlSum32 (xs.take k)` is finite". It would give a stronger theorem, but its statement would mention the fold model.

## What is proved (`Skeleton/ProofV2.lean`, `Skeleton/WitnessV2.lean`)

- `subroutine_ok_sumDslSpec_mono`: a rule of consequence for `subroutine_ok` on the `sumDslSpec` shape. It is proved from the trusted definitions by induction on `StepReaches`.
- `skeleton_sum_trusted_v2 : SkeletonSumTrustedV2`. This is T1 in trusted vocabulary (`sum_T1_trusted`) weakened by the power-form fold bound.
- `skeleton_v2_gamma_of_v2 : SkeletonSumTrustedV2 → SkeletonSumTrustedV2Gamma`, via Higham Lemma 3.1 `higham_gamma_bound`. The corollary itself is proved as `skeleton_sum_trusted_v2_gamma`.
- **`skeleton_v1_of_v2 : SkeletonSumTrustedV2 → SkeletonSumTrusted`**, so v2 is at least as strong as v1 everywhere. `skeleton_sum_trusted_via_v2` re-derives v1 this way. `sumAdmissible_iff_v2` states `SumAdmissible xs ↔ SumAdmissibleV2 xs ∧ (n-1)·u < 1`.
- `v1_admissible_empty`: `2^24 + 1 ≤ xs.length → ¬ SumAdmissible xs`.
- Non-vacuity of v2:
  - `zeros_admissible_v2 n`: `List.replicate n 0#32` is admissible for every `n`. The proof is symbolic and evaluates nothing at large `n`.
  - `zeros_post_exact`: on all-zero input, the v2 post forces `toReal32 r = 0`.
  - `skeleton_v2_zeros`: the v2 contract instantiated at any `n`.
  - `v2_nonvacuous_large`: at `n = 2^24+1`, the all-zero array is v2-admissible and not v1-admissible.
  - `skeleton_v2_nonvacuous_small` (`n = 3`, the v1 witness `wxs`): every `subroutine_ok` hypothesis holds at the concrete state `mkState sumCodeBytes wxs`, and there is an actual finite `Arm64.Steps` run that returns with a v2-accurate result.
  - Not done: a concrete machine state at large `n`. It would need about 64 MiB mapped in `mkState`. Large-`n` non-vacuity therefore covers the real-number spec plus the instantiated contract, not a machine run.
- `Skeleton/AxiomCheckV2.lean` checks with `#guard_msgs` that every main theorem uses only `[propext, Classical.choice, Quot.sound]`. The new files contain no sorry, admit, native_decide, bv_decide, implemented_by, extern or axiom.

Mutation kills (`Mutation/*`) are untouched and still build. They refer to v1, which is unchanged.
