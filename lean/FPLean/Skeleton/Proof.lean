import FPLean.Skeleton.Spec
import FPLean.Spikes.Sum.Proof
import FPLean.Lemmas.SumTreeProofs

/-! Proof of `SkeletonSum` (statement in `FPLean.Skeleton.Spec`): `sum_T1` (T1) weakened by
ProofLib's rule of consequence `AtomSep.AbiCallOk.conseq` with the post implication supplied by
`foldl_fadd32_error_of_bound` (T2). -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Skeleton

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- The T1 model is the T2 model: `sumModel` (left fold of `fpAdd fpFormat32 .RNE` from `+0`) is
`foldlSum32` (left fold of `fadd32` from `+0`). -/
theorem sumModel_eq_foldlSum32 (xs : List (BitVec 32)) : sumModel xs = foldlSum32 xs := rfl

/-- T2 for the T1 model: admissible inputs give an accurate `sumModel`. -/
theorem sumModel_accurate (xs : List (BitVec 32)) (h : SumAdmissible xs) :
    SumAccurate xs (sumModel xs) := by
  obtain ⟨hfin, hbnd, hu⟩ := h
  have e := foldl_fadd32_error_of_bound xs hfin hbnd
  rw [sumModel_eq_foldlSum32]
  unfold SumAccurate realSum absSum
  exact ⟨e.1, e.2.2 hu⟩

/-- The walking skeleton: T1 (`sum_T1`) + T2 (`sumModel_accurate`) via `AbiCallOk.conseq`. -/
theorem skeleton_sum : SkeletonSum := by
  intro onExit pl xs x dq hadm
  refine AbiCallOk.conseq (spec := sumSpec xs x dq) (Nat.le_refl _) (fun _ => Entails.refl _)
    ?_ (sum_T1 onExit pl xs x dq)
  intro rb rb'
  exact pure_sepConj_elim_left fun ⟨hv, hf⟩ =>
    pure_sepConj_intro_left ⟨sumModel xs, hv, sumModel_accurate xs hadm, hf⟩ Entails.rfl

end FPLean.Skeleton
