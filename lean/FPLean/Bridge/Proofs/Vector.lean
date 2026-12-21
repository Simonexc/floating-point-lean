import FPLean.Bridge.SpecVector
import FPLean.Bridge.Proofs.FAdd32
import FPLean.Trusted.Proofs.ISAExt

/-! Proofs of `Bridge/SpecVector.lean`: corollaries of the extension lemmas and the scalar bridge. -/

namespace FPLean.Bridge

open AsmCore Arm64 FPLean.Trusted

theorem faddV4S_lane_holds : FaddV4S_Lane := by
  intro _ _ rm rn rd s e he
  have h := execFaddV4S_lane rm rn rd s e he
  unfold fadd32
  exact h

theorem faddV4S_R1_holds : FaddV4S_R1 := by
  intro _ _ rm rn rd s e he a b r ha hb hr
  rw [hr, faddV4S_lane_holds rm rn rd s e he, ← ha, ← hb]
  exact fadd32_R1_holds a b

theorem faddV4S_relError_holds : FaddV4S_RelError := by
  intro _ _ rm rn rd s e he a b r ha hb hr
  rw [hr, faddV4S_lane_holds rm rn rd s e he, ← ha, ← hb]
  exact fadd32_relError_holds a b

private theorem foldl_faddaStep_fst (z : BitVec 2048) (l : List Nat) (acc f : BitVec 32) :
    (l.foldl (faddaStep z) (acc, f)).1 =
      l.foldl (fun a k => (fadd32 a (Sve.getZElem z k 32)).1) acc := by
  induction l generalizing acc f with
  | nil => rfl
  | cons k l ih => simp only [List.foldl_cons]; exact ih _ _

theorem fadda_fold_holds : Fadda_Fold := by
  intro OsExt VmExt pg zm vdn s
  have hread : ∀ (t : CpuState OsExt VmExt) (v : BitVec 32) (f : BitVec 32),
      (((t.writeVReg32 vdn v).orFpsr f).advancePC).readVReg32 vdn = v := by
    intro t v f
    simp [CpuState.readVReg32, CpuState.writeVReg32, CpuState.readVReg128, CpuState.writeVReg128,
      CpuState.orFpsr, CpuState.advancePC, VRegFile.read, VRegFile.write]
  unfold execFaddaS
  simp only
  rw [hread, faddaLoop_eq_foldl, foldl_faddaStep_fst, List.range_eq_range']

end FPLean.Bridge
