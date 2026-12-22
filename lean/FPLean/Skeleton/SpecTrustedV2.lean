-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import FPLean.Skeleton.SpecTrusted

/-!
# Walking skeleton v2: power-form bound as the primary guarantee (CP1 review item S2)

`SkeletonSumTrusted` (v1, `Skeleton/SpecTrusted.lean`, unchanged) requires `SumAdmissible xs`,
whose third conjunct `(n-1)·u < 1` (`u = 2^-24`) makes its domain **empty for every
`n ≥ 2^24 + 1`**, including all-zero arrays (`v1_admissible_empty`, `Skeleton/ProofV2.lean`).

v2 states the same trusted judgment (`Specs.Dsl.subroutine_ok`, same code bytes, same `sumPre`,
same `sumDslSpec` shape, same `EntryOk`) with

* admissibility `SumAdmissibleV2`: v1 without the `(n-1)·u < 1` conjunct — all inputs finite and
  the real-number sufficient no-overflow condition `(1+u)^(n-1)·Σ|xᵢ| < 2^128 - 2^103`. These are
  the only hypotheses the power-form fold bound (`foldl_fadd32_error_of_bound`) uses: finite leaves
  and no overflow at any partial sum (the sufficient condition implies the latter). All-zero arrays
  are admissible for every `n` (`zeros_admissible_v2`);
* real postcondition `SumAccurateV2`: the result `r` is finite and
  `|r - Σxᵢ| ≤ ((1+u)^(n-1) - 1)·Σ|xᵢ|` (no `γ`, defined for every `n`);
* flags, register and memory parts identical to v1 (`FPSR = FPSR₀ ||| sumFlags xs`, buffer
  returned unchanged, frame, ABI, termination, no fault — all inside `subroutine_ok`).

The `γ` form is a separately stated conditional corollary, `SkeletonSumTrustedV2Gamma`:
under `SumAdmissibleV2 xs` **and** `(n-1)·u < 1`, the v1 post `sumRealPost` (γ_{n-1} bound).
`SumAdmissible xs ↔ SumAdmissibleV2 xs ∧ (n-1)·u < 1`, so `SkeletonSumTrustedV2Gamma` is v1 with
its hypothesis split; `Skeleton/ProofV2.lean` proves `SkeletonSumTrustedV2 → SkeletonSumTrusted`.
-/

set_option autoImplicit false

namespace FPLean.Skeleton

open Arm64 FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- v2 admissible inputs: all finite; no partial sum can overflow (sufficient condition over ℝ).
No condition on `n`. -/
def SumAdmissibleV2 (xs : List (BitVec 32)) : Prop :=
  (∀ b ∈ xs, IsFinite32 b) ∧
  (1 + u32) ^ (xs.length - 1) * absSum xs < ovfThreshold32

/-- v2 real-number accuracy of a returned binary32 `r`: finite and within
`((1+u)^(n-1) - 1) · Σ|xᵢ|` of `Σ xᵢ`. -/
def SumAccurateV2 (xs : List (BitVec 32)) (r : BitVec 32) : Prop :=
  IsFinite32 r ∧ |toReal32 r - realSum xs| ≤ ((1 + u32) ^ (xs.length - 1) - 1) * absSum xs

/-- v2 real-number post: `v0 = zeroExtend 128 r` with `SumAccurateV2 xs r`;
`FPSR = FPSR₀ ||| sumFlags xs`. -/
def sumRealPostV2 (xs : List (BitVec 32)) (s0 sf : State) : Prop :=
  ∃ r : BitVec 32, sf.readVReg128 0#5 = r.zeroExtend 128 ∧ SumAccurateV2 xs r ∧
    sf.fpsr = s0.fpsr ||| sumFlags xs

/-- **Walking skeleton v2, trusted vocabulary (primary guarantee)**: power-form error bound, total
correctness under `Arm64.Step Program.pureMem`, for every `n`. -/
def SkeletonSumTrustedV2 : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), SumAdmissibleV2 xs → EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs (sumRealPostV2 xs))

/-- **Walking skeleton v2, γ corollary**: additionally assuming `(n-1)·u < 1`, the result is within
`γ_{n-1} · Σ|xᵢ|` (the v1 post `sumRealPost`). -/
def SkeletonSumTrustedV2Gamma : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), SumAdmissibleV2 xs →
    ((xs.length - 1 : ℕ) : ℝ) * u32 < 1 → EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs (sumRealPost xs))

end FPLean.Skeleton
