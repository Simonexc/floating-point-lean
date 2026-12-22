-- STATUS: PARTLY APPROVED (CP1; approved declarations in ci/approved_statements.txt)
import FPLean.Lemmas.SumTree

/-!
# Real-number vocabulary of the walking skeleton (no ProofLib)

Shared by the ProofLib-level statement (`Skeleton/Spec.lean`) and the trusted-vocabulary statement
(`Skeleton/SpecTrusted.lean`). `u32 = 2^-24`, `gamma32 h = h·u/(1-h·u)`,
`ovfThreshold32 = 2^128 - 2^103` (`Lemmas/SumTree.lean`); `toReal32`, `IsFinite32` from
`Bridge/SpecFAdd32.lean`.
-/

set_option autoImplicit false

namespace FPLean.Skeleton

open FPLean.Bridge FPLean.Lemmas

/-- Exact real sum `Σ toReal32 xᵢ`. -/
noncomputable def realSum (xs : List (BitVec 32)) : ℝ := (xs.map toReal32).sum

/-- `Σ |toReal32 xᵢ|`. -/
noncomputable def absSum (xs : List (BitVec 32)) : ℝ := (xs.map fun b => |toReal32 b|).sum

/-- Admissible inputs: all finite; no partial sum can overflow (sufficient condition over ℝ);
`(n-1)·u < 1` so that `γ_{n-1}` is defined and positive. -/
def SumAdmissible (xs : List (BitVec 32)) : Prop :=
  (∀ b ∈ xs, IsFinite32 b) ∧
  (1 + u32) ^ (xs.length - 1) * absSum xs < ovfThreshold32 ∧
  ((xs.length - 1 : ℕ) : ℝ) * u32 < 1

/-- The real-number accuracy property of a returned binary32 value `r`. -/
def SumAccurate (xs : List (BitVec 32)) (r : BitVec 32) : Prop :=
  IsFinite32 r ∧ |toReal32 r - realSum xs| ≤ gamma32 (xs.length - 1) * absSum xs

end FPLean.Skeleton
