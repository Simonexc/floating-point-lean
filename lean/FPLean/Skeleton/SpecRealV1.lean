-- STATUS: SUPERSEDED (by Skeleton/SpecTrustedV2.lean, skeleton v2)
import FPLean.Skeleton.SpecReal

/-!
# Walking skeleton v1: admissibility (superseded by skeleton v2)

Moved unchanged from `Skeleton/SpecReal.lean` at Checkpoint 1 (decision 10 approved skeleton v2).
-/

set_option autoImplicit false

namespace FPLean.Skeleton

open FPLean.Bridge FPLean.Lemmas

/-- Admissible inputs: all finite; no partial sum can overflow (sufficient condition over ℝ);
`(n-1)·u < 1` so that `γ_{n-1}` is defined and positive. -/
def SumAdmissible (xs : List (BitVec 32)) : Prop :=
  (∀ b ∈ xs, IsFinite32 b) ∧
  (1 + u32) ^ (xs.length - 1) * absSum xs < ovfThreshold32 ∧
  ((xs.length - 1 : ℕ) : ℝ) * u32 < 1

end FPLean.Skeleton
