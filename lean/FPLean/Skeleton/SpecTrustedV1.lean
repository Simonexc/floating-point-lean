-- STATUS: SUPERSEDED (by Skeleton/SpecTrustedV2.lean, skeleton v2)
import FPLean.Skeleton.SpecTrusted
import FPLean.Skeleton.SpecRealV1

/-!
# Walking skeleton v1, trusted vocabulary (superseded by skeleton v2)

Moved unchanged from `Skeleton/SpecTrusted.lean` at Checkpoint 1 (decision 10 approved skeleton v2 and
retained `SumT1Trusted`, which stays in `SpecTrusted.lean`).
-/

set_option autoImplicit false

namespace FPLean.Skeleton

open Arm64 FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- **Walking skeleton, trusted vocabulary**: binary → real-number error bound, total correctness
under `Arm64.Step Program.pureMem`. -/
def SkeletonSumTrusted : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), SumAdmissible xs → EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs (sumRealPost xs))

end FPLean.Skeleton
