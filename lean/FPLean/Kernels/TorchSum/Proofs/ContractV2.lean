import FPLean.Kernels.TorchSum.Proofs.SpecialV2
import FPLean.Kernels.TorchSum.Proofs.Contract

/-!
# Contract v2: certification of the schedule, the model-level contract, and T1 ⇒ binary contract

* **Certification** (`scheduleCertifiesV2_neonWheel`): the current schedule model reads every input
  once and its depth is within the frozen budget `V2.refDepthD` (B4: the schedule certifies against
  the spec's fixed function; the spec does not depend on the schedule).
* **Model contract v2** (`torchSumContractV2_neonWheel`): `V2.TorchSumContractV2 (torchSum .neonWheel)`.
  Through the call model `accSum v o n x = o ⊕ inner` (`T1V2.lean`): `accSum_sumPost` gives
  `V2.SumPost o n x (accSum v o n x)` for every initial `o` and `n ≥ 1`.
* **v2 ⇒ v1** at the model level (`modelContractV1_of_V2`): every function-level clause of v1
  follows from v2 (v2 does not weaken v1).
* **T1 ⇒ binary contract** (`visContractV2_of_visT1V2`): `VisT1V2With ei sn code →
  V2.VisContractWith ei sn code`, so for the SVE128 and DEFAULT binaries Phase 2 has to prove only the
  bit-exact T1; also `V2.VisContractV2_SVE128 code → VisContract code` (v2 ⇒ v1 at the binary level).

Proof of the accuracy clauses: the call is the tree `accTree v n = add (leaf n) (innerTree v n)` over
`extIn o n x` (inputs `x 0 … x (n-1)`, and `o` at index `n`), whose leaves are a permutation of
`0 … n` and whose depth is `(schedule v n).depth ≤ depthD n`; then the generic T2 tree bound.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas AsmCore Arm64

-- see `Proofs/Contract.lean`: avoids unfolding `2^128 - 2^103 : ℝ` when projecting hypotheses
attribute [local irreducible] ovfThreshold32

/-! ## The frozen budget and certification -/

/-- Today the frozen reference equals v1's closed form (definitionally). -/
theorem refDepthD_eq_depthD (n : ℕ) : V2.refDepthD n = depthD n := rfl

theorem refDepthBound_eq_depthBound (n : ℕ) : V2.refDepthBound n = depthBound n := rfl

theorem realSum_v2 (n : ℕ) (x : ℕ → BitVec 32) : V2.realSum n x = realSum n x := rfl
theorem absSum_v2 (n : ℕ) (x : ℕ → BitVec 32) : V2.absSum n x = absSum n x := rfl

theorem refDepthD_le_refDepthBound (n : ℕ) : V2.refDepthD n ≤ V2.refDepthBound n :=
  depthD_le_depthBound n

/-- **Certificate** of a schedule against the frozen contract: every input read exactly once, and
the addition depth within `V2.refDepthD`. -/
def ScheduleCertifiesV2 (v : Variant) : Prop :=
  (∀ n : ℕ, (schedule v n).leaves.Perm (List.range n)) ∧
    ∀ n : ℕ, (schedule v n).depth ≤ V2.refDepthD n

theorem scheduleCertifiesV2 (v : Variant) (hv : v.IsNeonFamily) : ScheduleCertifiesV2 v :=
  ⟨schedule_coverage v hv, schedule_depth_le_depthD v hv⟩

/-- **Certification of the current schedule (wheel operand order)** against `V2.refDepthD`. -/
theorem scheduleCertifiesV2_neonWheel : ScheduleCertifiesV2 .neonWheel :=
  scheduleCertifiesV2 _ neonWheel_isNeonFamily

/-! ## The call model `accSum` -/

theorem schedule_eq_add (v : Variant) {n : ℕ} (hn : n ≠ 0) :
    schedule v n = .add .zero (innerTree v n) := by
  simp [schedule, innerTree, hn]

theorem torchSum_eq_accSum (v : Variant) {n : ℕ} (hn : n ≠ 0) (x : ℕ → BitVec 32) :
    torchSum v n x = accSum v 0#32 n x := by
  rw [torchSum, schedule_eq_add v hn]; rfl

theorem innerTree_perm (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) :
    (innerTree v n).leaves.Perm (List.range n) := by
  have := schedule_coverage v hv n
  rw [schedule_eq_add v hn] at this
  simpa [SumTree.leaves] using this

/-- The inputs `x 0, …, x (n-1)`, then `o` at index `n`. -/
def extIn (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) : ℕ → BitVec 32 :=
  fun i => if i < n then x i else o

/-- The tree of one call: `o ⊕ inner`, with `o` as leaf `n`. -/
def accTree (v : Variant) (n : ℕ) : SumTree := .add (.leaf n) (innerTree v n)

theorem eval_congr (x y : ℕ → BitVec 32) :
    ∀ t : SumTree, (∀ i ∈ t.leaves, x i = y i) → t.eval x = t.eval y
  | .zero, _ => rfl
  | .leaf i, h => h i (by simp [SumTree.leaves])
  | .add l r, h => by
    simp only [SumTree.eval]
    rw [eval_congr x y l fun i hi => h i (by simp [SumTree.leaves, hi]),
      eval_congr x y r fun i hi => h i (by simp [SumTree.leaves, hi])]

theorem innerTree_eval_extIn (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0)
    (o : BitVec 32) (x : ℕ → BitVec 32) :
    (innerTree v n).eval (extIn o n x) = (innerTree v n).eval x :=
  eval_congr _ _ _ fun i hi => by
    have : i < n := List.mem_range.mp ((innerTree_perm v hv hn).subset hi)
    simp [extIn, this]

theorem accTree_eval (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0)
    (o : BitVec 32) (x : ℕ → BitVec 32) : (accTree v n).eval (extIn o n x) = accSum v o n x := by
  simp only [accTree, SumTree.eval, accSum]
  rw [innerTree_eval_extIn v hv hn]
  simp [extIn]

theorem accTree_perm (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) :
    (accTree v n).leaves.Perm (List.range (n + 1)) := by
  simp only [accTree, SumTree.leaves, List.range_succ]
  exact (List.perm_append_singleton _ _).symm.trans
    (List.Perm.append_right _ (innerTree_perm v hv hn))

theorem accTree_depth (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) :
    (accTree v n).depth ≤ depthD n := by
  have := schedule_depth_le_depthD v hv n
  rw [schedule_eq_add v hn] at this
  simpa [accTree, SumTree.depth] using this

theorem sum_extIn (f : BitVec 32 → ℝ) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) :
    ∑ i ∈ Finset.range (n + 1), f (extIn o n x i) = f o + ∑ i ∈ Finset.range n, f (x i) := by
  rw [Finset.sum_range_succ, add_comm]
  congr 1
  · simp [extIn]
  · exact Finset.sum_congr rfl fun i hi => by simp [extIn, Finset.mem_range.mp hi]

theorem extIn_mem (P : BitVec 32 → Prop) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32)
    (h : V2.AllInputs o n x P) (i : ℕ) : P (extIn o n x i) := by
  unfold extIn; split
  · exact h.2 i (by assumption)
  · exact h.1

/-! ## Accuracy of one call -/

section Accuracy
variable (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) (o : BitVec 32) (x : ℕ → BitVec 32)
include hv hn

theorem accTree_facts {h : ℕ} (hh : depthD n ≤ h) (hadm : V2.AdmissibleFor h o n x) :
    (SumTree.ofTorch (accTree v n)).depthNZ ≤ h ∧
    (SumTree.ofTorch (accTree v n)).LeavesFinite (extIn o n x) ∧
    (SumTree.ofTorch (accTree v n)).NoOverflow (extIn o n x) ∧
    (SumTree.ofTorch (accTree v n)).exact (extIn o n x) = toReal32 o + V2.realSum n x ∧
    (SumTree.ofTorch (accTree v n)).sumAbs (extIn o n x) = |toReal32 o| + V2.absSum n x := by
  have hperm : (SumTree.ofTorch (accTree v n)).leaves.Perm (List.range (n + 1)) := by
    rw [SumTree.leaves_ofTorch]; exact accTree_perm v hv hn
  obtain ⟨hex, habs⟩ := sumTree_coverage_holds (n + 1) (extIn o n x) _ hperm
  have hdep : (SumTree.ofTorch (accTree v n)).depthNZ ≤ h :=
    (SumTree.depthNZ_le_depth _).trans (by rw [SumTree.depth_ofTorch]; exact (accTree_depth v hv hn).trans hh)
  have hlf : (SumTree.ofTorch (accTree v n)).LeavesFinite (extIn o n x) := fun i hi =>
    extIn_mem _ o n x hadm.1 i
  have hsum : (SumTree.ofTorch (accTree v n)).sumAbs (extIn o n x) = |toReal32 o| + V2.absSum n x := by
    rw [habs, sum_extIn (fun a => |toReal32 a|)]; rfl
  refine ⟨hdep, hlf, sumTree_noOverflowSuff_holds _ _ _ hdep hlf (by rw [hsum]; exact hadm.2), ?_, hsum⟩
  rw [hex, sum_extIn toReal32]; rfl

theorem accSum_accuracy {h : ℕ} (hh : depthD n ≤ h) : V2.AccuracyPost h o n x (accSum v o n x) := by
  intro hadm
  obtain ⟨hdep, hlf, hno, hex, hsum⟩ := accTree_facts v hv hn o x hh hadm
  have := sumTree_error_holds _ _ _ hdep hlf hno
  rw [SumTree.eval_ofTorch, accTree_eval v hv hn, hex, hsum] at this
  exact this

theorem accSum_gamma {h : ℕ} (hh : depthD n ≤ h) : V2.GammaPost h o n x (accSum v o n x) := by
  intro hadm hu
  obtain ⟨hdep, hlf, hno, hex, hsum⟩ := accTree_facts v hv hn o x hh hadm
  have := sumTree_errorGamma_holds _ _ _ hdep hu hlf hno
  rw [SumTree.eval_ofTorch, accTree_eval v hv hn, hex, hsum] at this
  exact this

end Accuracy

theorem fadd32_neg_pos {a b : BitVec 32} (ha : InfOrNaN negInf32 a) (hb : InfOrNaN posInf32 b) :
    IsNaN32 (fadd32 a b).1 := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · rw [fadd32_inf_inf_opp _ _ isInf32_negInf isInf32_posInf
        (by rw [sign32_posInf, sign32_negInf]; decide)]
      exact isNaN32_default
    · exact fadd32_nan_right hb
  · exact fadd32_nan_left ha

theorem finPart_isFinite (a : BitVec 32) : IsFinite32 (V2.finPart a) := by
  unfold V2.finPart; split
  · assumption
  · exact GenericInf.isFinite32_zero

/-! ## Special values of one call -/

section Special
variable (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) (o : BitVec 32) (x : ℕ → BitVec 32)
include hv hn

theorem mem_inner {i : ℕ} (hi : i < n) : i ∈ (innerTree v n).leaves :=
  (innerTree_perm v hv hn).symm.subset (List.mem_range.mpr hi)

omit hv hn in
theorem accSum_eq_fadd : accSum v o n x = (fadd32 o ((innerTree v n).eval x)).1 := rfl

omit hv hn in
theorem accSum_quiet : IsNaN32 (accSum v o n x) → IsQNaN32 (accSum v o n x) :=
  fun h => fadd32_isQNaN_of_isNaN h

theorem accSum_zero (h : V2.AllInputs o n x IsZero32) :
    IsZero32 (accSum v o n x) ∧ (sign32 o = false → accSum v o n x = 0#32) := by
  have hz : IsZero32 ((innerTree v n).eval x) := eval_isZero x _ fun i hi =>
    h.2 i (List.mem_range.mp ((innerTree_perm v hv hn).subset hi))
  exact ⟨fadd32_isZero h.1 hz, fun hs => fadd32_posZero_left h.1 hs hz⟩

theorem accSum_nan (h : V2.AnyInput o n x IsNaN32) : IsQNaN32 (accSum v o n x) := by
  apply accSum_quiet v
  rcases h with h | ⟨i, hi, h⟩
  · exact fadd32_nan_left h
  · exact fadd32_nan_right (eval_nan x i h _ (mem_inner v hv hn hi))

theorem accSum_nonfinite (h : V2.AnyInput o n x fun a => ¬ IsFinite32 a) :
    ¬ IsFinite32 (accSum v o n x) := by
  rcases h with h | ⟨i, hi, h⟩
  · exact fadd32_nonfinite (Or.inl h)
  · exact fadd32_nonfinite (Or.inr (eval_nonfinite x i h _ (mem_inner v hv hn hi)))

theorem accSum_posNeg (hp : V2.AnyInput o n x (· = V2.posInf32))
    (hq : V2.AnyInput o n x (· = V2.negInf32)) : IsQNaN32 (accSum v o n x) := by
  apply accSum_quiet v
  rcases hp with hp | ⟨i, hi, hp⟩ <;> rcases hq with hq | ⟨j, hj, hq⟩
  · exact absurd (hp.symm.trans hq) (by decide)
  · exact fadd32_pos_neg (Or.inl hp) (eval_infOrNaN x _ isInf32_negInf j hq _ (mem_inner v hv hn hj))
  · exact fadd32_neg_pos (Or.inl hq) (eval_infOrNaN x _ isInf32_posInf i hp _ (mem_inner v hv hn hi))
  · exact fadd32_nan_right (eval_pos_neg x i j hp hq _ (mem_inner v hv hn hi) (mem_inner v hv hn hj))

theorem accSum_inf (inf : BitVec 32) (hinf : IsInf32 inf) (hany : V2.AnyInput o n x (· = inf))
    (hall : V2.AllInputs o n x fun a => IsFinite32 a ∨ a = inf)
    (hov : (1 + u32) ^ V2.refDepthD n *
      (|toReal32 (V2.finPart o)| + V2.absSum n (fun i => V2.finPart (x i))) < ovfThreshold32) :
    accSum v o n x = inf := by
  set t := SumTree.ofTorch (accTree v n)
  set x' := extIn o n x
  set y : ℕ → BitVec 32 := fun i => V2.finPart (x' i)
  have hperm : t.leaves.Perm (List.range (n + 1)) := by
    rw [SumTree.leaves_ofTorch]; exact accTree_perm v hv hn
  have hlt : ∀ i ∈ t.leaves, i < n + 1 := fun i hi => List.mem_range.mp (hperm.subset hi)
  have hxy : ∀ i ∈ t.leaves, y i = x' i ∨ x' i = inf := fun i hi => by
    rcases extIn_mem _ o n x hall i with hf | he
    · left; show V2.finPart (x' i) = x' i; unfold V2.finPart; split
      · rfl
      · contradiction
    · exact Or.inr he
  have hlf : t.LeavesFinite y := fun i _ => finPart_isFinite _
  have hdep : t.depthNZ ≤ V2.refDepthD n :=
    (SumTree.depthNZ_le_depth _).trans (by rw [SumTree.depth_ofTorch]; exact accTree_depth v hv hn)
  have hsum : t.sumAbs y = |toReal32 (V2.finPart o)| + V2.absSum n (fun i => V2.finPart (x i)) := by
    obtain ⟨-, habs⟩ := sumTree_coverage_holds (n + 1) y t hperm
    rw [habs]
    have : ∀ i, y i = extIn (V2.finPart o) n (fun i => V2.finPart (x i)) i := fun i => by
      simp only [y, x', extIn]; split <;> rfl
    simp only [this]
    rw [sum_extIn (fun a => |toReal32 a|)]; rfl
  have hno : t.NoOverflow y := sumTree_noOverflowSuff_holds _ _ _ hdep hlf (by rw [hsum]; exact hov)
  have hex : ∃ i ∈ t.leaves, x' i = inf := by
    rw [SumTree.leaves_ofTorch]
    rcases hany with h | ⟨i, hi, h⟩
    · exact ⟨n, by simp [accTree, SumTree.leaves], by simp [x', extIn, h]⟩
    · refine ⟨i, ?_, by simp [x', extIn, hi, h]⟩
      simp only [accTree, SumTree.leaves]
      exact List.mem_cons_of_mem _ (mem_inner v hv hn hi)
  have := (GenericInf.eval_inf_sign x' y inf hinf t hxy hlf hno).1 hex
  rw [SumTree.eval_ofTorch, accTree_eval v hv hn] at this
  exact this

theorem accSum_special : V2.SpecialPost o n x (accSum v o n x) :=
  ⟨accSum_zero v hv hn o x, accSum_nan v hv hn o x, accSum_quiet v o x,
    accSum_nonfinite v hv hn o x, accSum_posNeg v hv hn o x,
    fun inf hinf hany hall hov => accSum_inf v hv hn o x inf hinf hany hall hov⟩

/-- **One call satisfies the v2 post**, for every initial `o` and `n ≥ 1`. -/
theorem accSum_sumPost : V2.SumPost o n x (accSum v o n x) :=
  ⟨accSum_accuracy v hv hn o x (refDepthD_eq_depthD n).ge, accSum_gamma v hv hn o x (refDepthD_eq_depthD n).ge,
    accSum_accuracy v hv hn o x (depthD_le_depthBound n), accSum_special v hv hn o x⟩

end Special

/-! ## The model-level contract v2 -/

theorem toReal32_zero : toReal32 0#32 = 0 := toReal32_zero_of _ ⟨by decide, by decide⟩

theorem not_isNaN_zero : ¬ IsNaN32 0#32 := not_isNaN_of_isFinite GenericInf.isFinite32_zero

/-- The empty sum. -/
theorem sumPost_empty (x : ℕ → BitVec 32) : V2.SumPost 0#32 0 x 0#32 := by
  have hacc : ∀ h, V2.AccuracyPost h 0#32 0 x 0#32 := fun h _ =>
    ⟨GenericInf.isFinite32_zero, by simp [V2.realSum, V2.absSum, toReal32_zero]⟩
  refine ⟨hacc _, fun _ _ => by simp [V2.realSum, V2.absSum, toReal32_zero], hacc _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => ⟨isZero32_zero, fun _ => rfl⟩
  · rintro (h | ⟨i, hi, _⟩)
    · exact absurd h not_isNaN_zero
    · exact absurd hi (Nat.not_lt_zero _)
  · exact fun h => absurd h not_isNaN_zero
  · rintro (h | ⟨i, hi, _⟩)
    · exact absurd GenericInf.isFinite32_zero h
    · exact absurd hi (Nat.not_lt_zero _)
  · rintro (h | ⟨i, hi, _⟩)
    · exact absurd h (by decide)
    · exact absurd hi (Nat.not_lt_zero _)
  · rintro inf hinf (h | ⟨i, hi, _⟩)
    · exact absurd (h ▸ hinf) (fun hi => GenericInf.isFinite32_zero hi.1)
    · exact absurd hi (Nat.not_lt_zero _)

theorem torchSumContractV2 (v : Variant) (hv : v.IsNeonFamily) : V2.TorchSumContractV2 (torchSum v) := by
  refine ⟨fun x => rfl, fun n x => ?_⟩
  by_cases hn : n = 0
  · subst hn; exact sumPost_empty x
  · rw [torchSum_eq_accSum v hn]; exact accSum_sumPost v hv hn 0#32 x

/-- **Model-level contract v2 for the wheel's operand order.** -/
theorem torchSumContractV2_neonWheel : V2.TorchSumContractV2 (torchSum .neonWheel) :=
  torchSumContractV2 _ neonWheel_isNeonFamily

/-- Model-level contract v2 for the source operand order. -/
theorem torchSumContractV2_neon : V2.TorchSumContractV2 (torchSum .neon) :=
  torchSumContractV2 _ neon_isNeonFamily

/-- **v2 does not weaken v1 (model level)**: v1's accuracy (three forms) and special-value clauses
follow from v2 for any variant. (`Schedule_Coverage`/`Schedule_Depth` are certification, above.) -/
theorem modelContractV1_of_V2 (v : Variant) (h : V2.TorchSumContractV2 (torchSum v)) :
    TorchSum_Accuracy v ∧ TorchSum_AccuracyGamma v ∧ TorchSum_AccuracyAstra v ∧ TorchSum_Special v := by
  have adm : ∀ {k n : ℕ} {x : ℕ → BitVec 32}, AdmissibleFor k n x → V2.AdmissibleFor k 0#32 n x :=
    fun hadm => ⟨⟨GenericInf.isFinite32_zero, hadm.1⟩, by
      simpa [toReal32_zero, realSum_v2, absSum_v2, refDepthD_eq_depthD, refDepthBound_eq_depthBound] using hadm.2⟩
  refine ⟨fun n x hadm => ?_, fun n x hadm hu => ?_, fun n x hadm => ?_, ?_⟩
  · have := (h.2 n x).1 (adm hadm)
    simpa [toReal32_zero, realSum_v2, absSum_v2, refDepthD_eq_depthD, refDepthBound_eq_depthBound] using this
  · have := (h.2 n x).2.1 (adm hadm) hu
    simpa [toReal32_zero, realSum_v2, absSum_v2, refDepthD_eq_depthD, refDepthBound_eq_depthBound] using this
  · have := (h.2 n x).2.2.1 (adm hadm)
    simpa [toReal32_zero, realSum_v2, absSum_v2, refDepthD_eq_depthD, refDepthBound_eq_depthBound] using this
  · refine ⟨h.1, fun n x hx => ((h.2 n x).2.2.2.2.1 (Or.inr hx)).1,
      fun n x hx => (h.2 n x).2.2.2.2.2.2.1 (Or.inr hx), fun n x hp hq => ?_⟩
    exact ((h.2 n x).2.2.2.2.2.2.2.1 (Or.inr hp) (Or.inr hq)).1

end FPLean.TorchSum
