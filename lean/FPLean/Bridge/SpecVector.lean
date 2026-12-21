-- STATUS: PROPOSED (not approved)
import FPLean.Bridge.SpecFAdd32
import FPLean.Trusted.ISAExt

/-!
# Bridge spec: vector `FADD .4S` and SVE `FADDA .S` (trusted extension T-3) versus real rounding

Both forms are given semantics by the trusted extension `FPLean.Trusted` (TRUSTED.md T-3), built
from AlphaProof's `fpAdd fpFormat32 .RNE` (`FPCR = 0`). The statements below connect them to the
scalar bridge (`SpecFAdd32`): every lane of a vector `FADD` and every step of an `FADDA` is one
`fadd32`, so R1/R2/R3 of `SpecFAdd32` apply lane by lane / step by step, and the generic T2 bound
(`Lemmas/SpecSumTree.lean`) applies to `FADDA` as a left fold.
-/

namespace FPLean.Bridge

open AsmCore Arm64 FPLean.Trusted

/-- **V-lane.** Lane `e < 4` of the result of `FADD Vd.4S, Vn.4S, Vm.4S` is `fadd32` (result bits)
of lanes `e` of the operands; the FPSR flags written are the OR of the four lanes' flags. -/
def FaddV4S_Lane : Prop :=
  ∀ {OsExt VmExt : Type} (rm rn rd : BitVec 5) (s : CpuState OsExt VmExt) (e : Nat), e < 4 →
    lane32 ((execFaddV4S rm rn rd s).readVReg128 rd) e =
      (fadd32 (lane32 (s.readVReg128 rn) e) (lane32 (s.readVReg128 rm) e)).1

/-- **V-R1.** Lane-wise exact RNE rounding: finite lanes, no overflow ⇒ the result lane is finite and
equals `roundRNE32` of the exact real sum. -/
def FaddV4S_R1 : Prop :=
  ∀ {OsExt VmExt : Type} (rm rn rd : BitVec 5) (s : CpuState OsExt VmExt) (e : Nat), e < 4 →
    ∀ a b r : BitVec 32, a = lane32 (s.readVReg128 rn) e → b = lane32 (s.readVReg128 rm) e →
    r = lane32 ((execFaddV4S rm rn rd s).readVReg128 rd) e →
    IsFinite32 a → IsFinite32 b → |toReal32 a + toReal32 b| < 2 ^ 128 - 2 ^ 103 →
    IsFinite32 r ∧ toReal32 r = roundRNE32 (toReal32 a + toReal32 b)

/-- **V-R2.** Lane-wise standard model, no absolute term. -/
def FaddV4S_RelError : Prop :=
  ∀ {OsExt VmExt : Type} (rm rn rd : BitVec 5) (s : CpuState OsExt VmExt) (e : Nat), e < 4 →
    ∀ a b r : BitVec 32, a = lane32 (s.readVReg128 rn) e → b = lane32 (s.readVReg128 rm) e →
    r = lane32 ((execFaddV4S rm rn rd s).readVReg128 rd) e →
    IsFinite32 a → IsFinite32 b → IsFinite32 r →
    ∃ δ : ℝ, |δ| ≤ (2 : ℝ) ^ (-24 : ℤ) ∧ toReal32 r = (toReal32 a + toReal32 b) * (1 + δ)

/-- **FADDA-fold.** `FADDA Sdn, Pg, Sdn, Zm.S` writes to `Sdn` the left fold of `fadd32` (result
bits) over the active `.S` elements of `Zm` in increasing element order, starting from the old
`Sdn`; inactive elements are skipped. (With `FPCR = 0`; any `VL`.) -/
def Fadda_Fold : Prop :=
  ∀ {OsExt VmExt : Type} (pg : BitVec 3) (zm vdn : BitVec 5) (s : CpuState OsExt VmExt),
    (execFaddaS pg zm vdn s).readVReg32 vdn =
      ((List.range (SveElemSize.S32.lanes s.sve.vlBytes)).filter
          (fun k => Sve.activePredElem (s.readPReg (pg.zeroExtend 4)) k 4)).foldl
        (fun acc k => (fadd32 acc (Sve.getZElem (s.readZReg zm) k 32)).1) (s.readVReg32 vdn)

end FPLean.Bridge
-- planted change (gate self-test; reverted in the next commit)
