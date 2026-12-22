-- STATUS: PROPOSED (not approved)
import FPLean.Kernels.TorchSum.SpecV2_2
import FPLean.Kernels.TorchSum.SpecV2_1Binary

/-!
# Binary-level contract v2.2 (proposed; the Phase 2 target shape)

Moved unchanged from `SpecV2_2.lean` at Checkpoint 1 (decision 4: the binary-level statements are the
Phase 2 target in the v2.2 shape, not approved yet).
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2_2

open FPLean.Bridge FPLean.Lemmas FPLean.TorchSum.V2

/-! ## Binary-level contract v2.2 (same shape as v2 and v2.1; FPSR policy of v2.1) -/

section Binary

open Arm64

/-- Contract exit predicate, v2.2. -/
def visContractPost (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  SumPostV2_2 o xs.length (xsFun xs) r ∧ V2_1.FpsrPost s0 sf

/-- **Binary contract v2.2, generic form**: v2's `VisContractWith` with the v2.2 exit predicate. -/
def VisContractWith (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (VisCodeAt code entry) entry
      (visSpec stackNeed xs o (visContractPost xs o)) entryInv

/-- SVE128 binary contract v2.2. -/
def VisContractV2_2_SVE128 (code : List (BitVec 8)) : Prop :=
  VisContractWith VL128 visStackSVE128 code

/-- DEFAULT binary contract v2.2. -/
def VisContractV2_2_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisContractWith (fun _ => True) visStackDEFAULT code

end Binary

end FPLean.TorchSum.V2_2
