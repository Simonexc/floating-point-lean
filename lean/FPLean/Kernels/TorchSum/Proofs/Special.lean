import FPLean.Kernels.TorchSum.Spec
import FPLean.Bridge.Proofs.FAdd32Special

/-!
# Special values through a summation tree (`TorchSum_Special`)

From the bridge's bit-level special cases (`Bridge/Proofs/FAdd32Special.lean`): a NaN operand gives a
NaN; a non-finite operand gives a non-finite result; `+∞`-or-NaN absorbs everything into `+∞`-or-NaN
(same for `-∞`); `(+∞ or NaN) + (-∞ or NaN)` is a NaN. Then induction over the schedule tree.
These hold for every tree, so for every variant.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge SumTree

/-! ## Bit facts -/

theorem quiet_toNat (a : BitVec 32) : (a ||| 0x00400000#32).toNat = a.toNat ||| 2 ^ 22 := by
  rw [BitVec.toNat_or]; rfl

theorem isNaN32_quiet {a : BitVec 32} (ha : IsNaN32 a) : IsNaN32 (a ||| 0x00400000#32) := by
  unfold IsNaN32 exp32 frac32 at *
  rw [quiet_toNat]
  have e : (a.toNat ||| 2 ^ 22) / 2 ^ 23 = a.toNat / 2 ^ 23 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_left_iff_imp, decide_eq_true_eq]; omega
  refine ⟨by rw [e]; exact ha.1, fun h0 => ?_⟩
  have := congrArg (fun z => Nat.testBit z 22) h0
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow] at this
  simp at this

theorem classify32 (a : BitVec 32) : IsNaN32 a ∨ IsInf32 a ∨ IsFinite32 a := by
  unfold IsNaN32 IsInf32 IsFinite32; tauto

theorem not_isFinite_of_isNaN {a : BitVec 32} (h : IsNaN32 a) : ¬ IsFinite32 a := fun hf => hf h.1
theorem not_isFinite_of_isInf {a : BitVec 32} (h : IsInf32 a) : ¬ IsFinite32 a := fun hf => hf h.1

theorem isNaN32_default : IsNaN32 0x7FC00000#32 := by unfold IsNaN32 exp32 frac32; decide
theorem isInf32_posInf : IsInf32 posInf32 := by unfold IsInf32 exp32 frac32 posInf32; decide
theorem isInf32_negInf : IsInf32 negInf32 := by unfold IsInf32 exp32 frac32 negInf32; decide
theorem sign32_posInf : sign32 posInf32 = false := by unfold sign32 posInf32; decide
theorem sign32_negInf : sign32 negInf32 = true := by unfold sign32 negInf32; decide

/-- An infinity is determined by its sign. -/
theorem inf_eq_of_sign {a b : BitVec 32} (ha : IsInf32 a) (hb : IsInf32 b) (hs : sign32 a = sign32 b) :
    a = b := by
  unfold IsInf32 exp32 frac32 at ha hb
  unfold sign32 at hs
  have h1 := a.isLt; have h2 := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [decide_eq_decide] at hs
  omega

/-! ## One addition -/

theorem fadd32_nan_left {a b : BitVec 32} (ha : IsNaN32 a) : IsNaN32 (fadd32 a b).1 := by
  by_cases hs : IsSNaN32 a
  · rw [fadd32_snan_left a b hs]; exact isNaN32_quiet ha
  · have hq : IsQNaN32 a := by
      have : frac32 a / 2 ^ 22 % 2 ≠ 0 := fun h => hs ⟨ha, h⟩
      unfold IsQNaN32; refine ⟨ha, ?_⟩; omega
    by_cases hbs : IsSNaN32 b
    · rw [fadd32_snan_right a b hs hbs]; exact isNaN32_quiet hbs.1
    · rw [fadd32_qnan_left a b hq hbs]; exact ha

theorem fadd32_nan_right {a b : BitVec 32} (hb : IsNaN32 b) : IsNaN32 (fadd32 a b).1 := by
  by_cases ha : IsNaN32 a
  · exact fadd32_nan_left ha
  · by_cases hbs : IsSNaN32 b
    · rw [fadd32_snan_right a b (fun h => ha h.1) hbs]; exact isNaN32_quiet hb
    · have hq : IsQNaN32 b := by
        have : frac32 b / 2 ^ 22 % 2 ≠ 0 := fun h => hbs ⟨hb, h⟩
        unfold IsQNaN32; refine ⟨hb, ?_⟩; omega
      rw [fadd32_qnan_right a b ha hq]; exact hb

theorem fadd32_nonfinite {a b : BitVec 32} (h : ¬ IsFinite32 a ∨ ¬ IsFinite32 b) :
    ¬ IsFinite32 (fadd32 a b).1 := by
  rcases classify32 a with ha | ha | ha
  · exact not_isFinite_of_isNaN (fadd32_nan_left ha)
  · rcases classify32 b with hb | hb | hb
    · exact not_isFinite_of_isNaN (fadd32_nan_right hb)
    · by_cases hs : sign32 a = sign32 b
      · rw [fadd32_inf_inf_same a b ha hb hs]; exact not_isFinite_of_isInf ha
      · rw [fadd32_inf_inf_opp a b ha hb hs]; exact not_isFinite_of_isNaN isNaN32_default
    · rw [fadd32_inf_left a b ha hb]; exact not_isFinite_of_isInf ha
  · rcases classify32 b with hb | hb | hb
    · exact not_isFinite_of_isNaN (fadd32_nan_right hb)
    · rw [fadd32_inf_right a b ha hb]; exact not_isFinite_of_isInf hb
    · exact fun _ => h.elim (fun h' => h' ha) (fun h' => h' hb)

/-- `r` is the infinity `inf` or a NaN. -/
def InfOrNaN (inf r : BitVec 32) : Prop := r = inf ∨ IsNaN32 r

theorem fadd32_infOrNaN_left {inf a b : BitVec 32} (hinf : IsInf32 inf) (ha : InfOrNaN inf a) :
    InfOrNaN inf (fadd32 a b).1 := by
  rcases ha with ha | ha
  · rw [ha]
    rcases classify32 b with hb | hb | hb
    · exact Or.inr (fadd32_nan_right hb)
    · by_cases hs : sign32 inf = sign32 b
      · rw [fadd32_inf_inf_same _ b hinf hb hs]; exact Or.inl rfl
      · rw [fadd32_inf_inf_opp _ b hinf hb hs]; exact Or.inr isNaN32_default
    · rw [fadd32_inf_left _ b hinf hb]; exact Or.inl rfl
  · exact Or.inr (fadd32_nan_left ha)

theorem fadd32_infOrNaN_right {inf a b : BitVec 32} (hinf : IsInf32 inf) (hb : InfOrNaN inf b) :
    InfOrNaN inf (fadd32 a b).1 := by
  rcases hb with hb | hb
  · rw [hb]
    rcases classify32 a with ha | ha | ha
    · exact Or.inr (fadd32_nan_left ha)
    · by_cases hs : sign32 a = sign32 inf
      · rw [fadd32_inf_inf_same a _ ha hinf hs]; exact Or.inl (inf_eq_of_sign ha hinf hs)
      · rw [fadd32_inf_inf_opp a _ ha hinf hs]; exact Or.inr isNaN32_default
    · rw [fadd32_inf_right a _ ha hinf]; exact Or.inl rfl
  · exact Or.inr (fadd32_nan_right hb)

theorem fadd32_pos_neg {a b : BitVec 32} (ha : InfOrNaN posInf32 a) (hb : InfOrNaN negInf32 b) :
    IsNaN32 (fadd32 a b).1 := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · rw [fadd32_inf_inf_opp _ _ isInf32_posInf isInf32_negInf (by rw [sign32_posInf, sign32_negInf]; decide)]
      exact isNaN32_default
    · exact fadd32_nan_right hb
  · exact fadd32_nan_left ha

/-! ## Trees -/

theorem eval_add' (x : ℕ → BitVec 32) (l r : SumTree) :
    (SumTree.add l r).eval x = (fadd32 (l.eval x) (r.eval x)).1 := rfl

theorem eval_nan (x : ℕ → BitVec 32) (i : ℕ) (hi : IsNaN32 (x i)) :
    ∀ t : SumTree, i ∈ t.leaves → IsNaN32 (t.eval x)
  | .zero, h => by simp [SumTree.leaves] at h
  | .leaf j, h => by simp [SumTree.leaves] at h; subst h; exact hi
  | .add l r, h => by
    rw [eval_add']
    simp only [SumTree.leaves, List.mem_append] at h
    rcases h with h | h
    · exact fadd32_nan_left (eval_nan x i hi l h)
    · exact fadd32_nan_right (eval_nan x i hi r h)

theorem eval_nonfinite (x : ℕ → BitVec 32) (i : ℕ) (hi : ¬ IsFinite32 (x i)) :
    ∀ t : SumTree, i ∈ t.leaves → ¬ IsFinite32 (t.eval x)
  | .zero, h => by simp [SumTree.leaves] at h
  | .leaf j, h => by simp [SumTree.leaves] at h; subst h; exact hi
  | .add l r, h => by
    rw [eval_add']
    simp only [SumTree.leaves, List.mem_append] at h
    rcases h with h | h
    · exact fadd32_nonfinite (Or.inl (eval_nonfinite x i hi l h))
    · exact fadd32_nonfinite (Or.inr (eval_nonfinite x i hi r h))

theorem eval_infOrNaN (x : ℕ → BitVec 32) (inf : BitVec 32) (hinf : IsInf32 inf) (i : ℕ) (hi : x i = inf) :
    ∀ t : SumTree, i ∈ t.leaves → InfOrNaN inf (t.eval x)
  | .zero, h => by simp [SumTree.leaves] at h
  | .leaf j, h => by simp [SumTree.leaves] at h; subst h; exact Or.inl hi
  | .add l r, h => by
    rw [eval_add']
    simp only [SumTree.leaves, List.mem_append] at h
    rcases h with h | h
    · exact fadd32_infOrNaN_left hinf (eval_infOrNaN x inf hinf i hi l h)
    · exact fadd32_infOrNaN_right hinf (eval_infOrNaN x inf hinf i hi r h)

theorem eval_pos_neg (x : ℕ → BitVec 32) (i j : ℕ) (hi : x i = posInf32) (hj : x j = negInf32) :
    ∀ t : SumTree, i ∈ t.leaves → j ∈ t.leaves → IsNaN32 (t.eval x)
  | .zero, h, _ => by simp [SumTree.leaves] at h
  | .leaf k, h, h' => by
    simp [SumTree.leaves] at h h'; subst h h'
    rw [hi] at hj; exact absurd hj (by decide)
  | .add l r, h, h' => by
    rw [eval_add']
    simp only [SumTree.leaves, List.mem_append] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact fadd32_nan_left (eval_pos_neg x i j hi hj l h h')
    · exact fadd32_pos_neg (eval_infOrNaN x _ isInf32_posInf i hi l h)
        (eval_infOrNaN x _ isInf32_negInf j hj r h')
    · rw [show (fadd32 (l.eval x) (r.eval x)).1 = (fadd32 (l.eval x) (r.eval x)).1 from rfl]
      -- `-∞` on the left, `+∞` on the right
      have hl := eval_infOrNaN x _ isInf32_negInf j hj l h'
      have hr := eval_infOrNaN x _ isInf32_posInf i hi r h
      rcases hl with hl | hl
      · rcases hr with hr | hr
        · rw [hl, hr, fadd32_inf_inf_opp _ _ isInf32_negInf isInf32_posInf
            (by rw [sign32_posInf, sign32_negInf]; decide)]
          exact isNaN32_default
        · exact fadd32_nan_right hr
      · exact fadd32_nan_left hl
    · exact fadd32_nan_right (eval_pos_neg x i j hi hj r h h')

end FPLean.TorchSum
