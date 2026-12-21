import FPLean.Kernels.TorchSum.Proofs.Depth
import FPLean.Kernels.TorchSum.Proofs.Coverage
import FPLean.Kernels.TorchSum.Proofs.Special
import FPLean.Lemmas.SumTreeProofs
import FPLean.Lemmas.SumTreeTorch

/-!
# The model-level contract (a), for `neonWheel` (the wheel's operand order) and `neon`

Composition: coverage (`schedule_coverage`) gives `exact = Σ toReal32 xᵢ` and `sumAbs = Σ|xᵢ|`
(`sumTree_coverage_holds`); the depth lemma (`schedule_depth_le`) gives `depthNZ ≤ depth ≤ D(n)`;
the generic tree bound (`sumTree_error_holds`, `sumTree_errorGamma_holds`,
`sumTree_noOverflowSuff_holds`) is transferred through `SumTree.ofTorch`.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

-- Without this, projecting a hypothesis whose type mentions `ovfThreshold32 = 2^128 - 2^103 : ℝ`
-- (e.g. `hadm.2`) hits `maximum recursion depth` (the elaborator unfolds the real power).
attribute [local irreducible] ovfThreshold32

section
variable (v : Variant) (hv : v.IsNeonFamily) (n : ℕ) (x : ℕ → BitVec 32)
include hv

theorem ofTorch_perm : (SumTree.ofTorch (schedule v n)).leaves.Perm (List.range n) := by
  rw [SumTree.leaves_ofTorch]; exact schedule_coverage v hv n

theorem ofTorch_depthNZ_le {h : ℕ} (hh : depthD n ≤ h) : (SumTree.ofTorch (schedule v n)).depthNZ ≤ h :=
  (SumTree.depthNZ_le_depth _).trans
    (by rw [SumTree.depth_ofTorch]; exact (schedule_depth_le_depthD v hv n).trans hh)

theorem ofTorch_facts {h : ℕ} (hh : depthD n ≤ h) (hadm : AdmissibleFor h n x) :
    (SumTree.ofTorch (schedule v n)).LeavesFinite x ∧ (SumTree.ofTorch (schedule v n)).NoOverflow x ∧
      (SumTree.ofTorch (schedule v n)).exact x = realSum n x ∧
      (SumTree.ofTorch (schedule v n)).sumAbs x = absSum n x := by
  obtain ⟨hex, habs⟩ := sumTree_coverage_holds n x _ (ofTorch_perm v hv n)
  have hlf : (SumTree.ofTorch (schedule v n)).LeavesFinite x :=
    fun i hi => hadm.1 i (List.mem_range.mp ((ofTorch_perm v hv n).subset hi))
  refine ⟨hlf, sumTree_noOverflowSuff_holds x _ _ (ofTorch_depthNZ_le v hv n hh) hlf ?_, hex, habs⟩
  rw [habs]; exact hadm.2

end

theorem torchSum_accuracy_for (v : Variant) (hv : v.IsNeonFamily) (n h : ℕ) (hh : depthD n ≤ h)
    (x : ℕ → BitVec 32) (hadm : AdmissibleFor h n x) :
    IsFinite32 (torchSum v n x) ∧
      |toReal32 (torchSum v n x) - realSum n x| ≤ ((1 + u32) ^ h - 1) * absSum n x := by
  obtain ⟨hlf, hno, hex, habs⟩ := ofTorch_facts v hv n x hh hadm
  have := sumTree_error_holds x _ _ (ofTorch_depthNZ_le v hv n hh) hlf hno
  rw [SumTree.eval_ofTorch, hex, habs] at this
  exact this

theorem torchSum_accuracy (v : Variant) (hv : v.IsNeonFamily) : TorchSum_Accuracy v :=
  fun n x hadm => torchSum_accuracy_for v hv n _ le_rfl x hadm

theorem torchSum_accuracyAstra (v : Variant) (hv : v.IsNeonFamily) : TorchSum_AccuracyAstra v :=
  fun n x hadm => torchSum_accuracy_for v hv n _ (depthD_le_depthBound n) x hadm

theorem torchSum_accuracyGamma (v : Variant) (hv : v.IsNeonFamily) : TorchSum_AccuracyGamma v := by
  intro n x hadm hu
  obtain ⟨hlf, hno, hex, habs⟩ := ofTorch_facts v hv n x le_rfl hadm
  have := sumTree_errorGamma_holds x _ _ (ofTorch_depthNZ_le v hv n le_rfl) hu hlf hno
  rw [SumTree.eval_ofTorch, hex, habs] at this
  exact this

theorem torchSum_special (v : Variant) (hv : v.IsNeonFamily) : TorchSum_Special v := by
  have mem : ∀ n i, i < n → i ∈ (schedule v n).leaves := fun n i hi =>
    (schedule_coverage v hv n).symm.subset (List.mem_range.mpr hi)
  refine ⟨fun x => rfl, ?_, ?_, ?_⟩
  · rintro n x ⟨i, hi, hnan⟩
    exact eval_nan x i hnan _ (mem n i hi)
  · rintro n x ⟨i, hi, hnf⟩
    exact eval_nonfinite x i hnf _ (mem n i hi)
  · rintro n x ⟨i, hi, hp⟩ ⟨j, hj, hn⟩
    exact eval_pos_neg x i j hp hn _ (mem n i hi) (mem n j hj)

theorem modelContract (v : Variant) (hv : v.IsNeonFamily) : ModelContract v :=
  ⟨schedule_coverage v hv, schedule_depth_le_depthD v hv, torchSum_accuracy v hv,
    torchSum_accuracyGamma v hv, torchSum_accuracyAstra v hv, torchSum_special v hv⟩

/-- **(a) for the wheel's operand order** (the variant that matched the aarch64 wheel bit for bit). -/
theorem modelContract_neonWheel_holds : ModelContract .neonWheel := modelContract _ ⟨rfl, rfl, rfl⟩

/-- (a) for the source operand order. -/
theorem modelContract_neon_holds : ModelContract .neon := modelContract _ ⟨rfl, rfl, rfl⟩

end FPLean.TorchSum
