-- STATUS: PROPOSED (not approved)
import FPLean.Kernels.TorchSum.SpecV2Binary

/-!
# Binary-level contract v2.1 (proposed)

Moved unchanged from `SpecV2_1.lean` at Checkpoint 1 (decision 4: binary-level statements not
approved; decision 5: the FPSR policy with mask `0x15` is approved as policy, its definitions here
stay proposed).
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2_1

open FPLean.Bridge FPLean.Lemmas FPLean.TorchSum.V2

/-! ## Binary-level contract v2.1 (same shape as v2) -/

section Binary

open Arm64

/-- The cumulative exception bits a binary32 `FADD` can set with `FPCR = 0`, without `UFC`:
`IOC | OFC | IXC` (`0x15`). -/
def fpsrExcMask : BitVec 32 := fpsrIOC ||| fpsrOFC ||| fpsrIXC

/-- **FPSR policy, v2.1**: FPSR only gains cumulative exception bits among `IOC, OFC, IXC`. -/
def FpsrPost (s0 sf : State) : Prop :=
  ∃ f : BitVec 32, f &&& ~~~fpsrExcMask = 0#32 ∧ sf.fpsr = s0.fpsr ||| f

/-- Contract exit predicate, v2.1. -/
def visContractPost (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  SumPostV2_1 o xs.length (xsFun xs) r ∧ FpsrPost s0 sf

/-- **Binary contract v2.1, generic form**: v2's `VisContractWith` with the v2.1 exit predicate. -/
def VisContractWith (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (VisCodeAt code entry) entry
      (visSpec stackNeed xs o (visContractPost xs o)) entryInv

/-- SVE128 binary contract v2.1. -/
def VisContractV2_1_SVE128 (code : List (BitVec 8)) : Prop :=
  VisContractWith VL128 visStackSVE128 code

/-- DEFAULT binary contract v2.1. -/
def VisContractV2_1_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisContractWith (fun _ => True) visStackDEFAULT code

end Binary

end FPLean.TorchSum.V2_1
