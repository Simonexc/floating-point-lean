-- STATUS: PROPOSED (not approved)
import FPLean.Kernels.TorchSum.T1V2
import FPLean.Kernels.TorchSum.SpecV2Binary

/-!
# T1 statement (v2 shape) for the DEFAULT binary (proposed)

Moved unchanged from `T1V2.lean` at Checkpoint 2, which approved only `VisT1V2_SVE128`.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge AsmCore Arm64

section Binary

/-- T1 for the DEFAULT binary (no VL requirement, 160-byte frame). -/
def VisT1V2_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisT1V2With (fun _ => True) V2.visStackDEFAULT code

end Binary

end FPLean.TorchSum
