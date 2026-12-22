-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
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

/-- The real-number accuracy property of a returned binary32 value `r`. -/
def SumAccurate (xs : List (BitVec 32)) (r : BitVec 32) : Prop :=
  IsFinite32 r ∧ |toReal32 r - realSum xs| ≤ gamma32 (xs.length - 1) * absSum xs

end FPLean.Skeleton
