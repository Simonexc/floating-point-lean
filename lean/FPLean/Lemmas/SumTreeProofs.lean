import FPLean.Lemmas.SpecSumTree
import FPLean.Bridge.Proofs.FAdd32

/-!
# Proofs: T2 for binary32 summation trees (layer L2)

Each addition node is handled by the bridge theorem `fadd32_rel_error` (`|δ| ≤ 2^-24`, no absolute
term, valid through gradual underflow); an addition with an operand that reads no input is exact
(`roundRNE32_toReal32`).
-/

set_option maxRecDepth 10000

namespace FPLean.Lemmas

open FPLean.Bridge SumTree

variable {α : Type}

/-! ## Elementary facts -/

theorem u32_nonneg : (0 : ℝ) ≤ u32 := by unfold u32; positivity

theorem u32_eq : u32 = (2 : ℝ) ^ (-24 : ℤ) := rfl

theorem one_le_one_add_u32_pow (h : ℕ) : (1 : ℝ) ≤ (1 + u32) ^ h :=
  one_le_pow₀ (by linarith [u32_nonneg])

theorem one_add_u32_pow_mono {a b : ℕ} (hab : a ≤ b) : (1 + u32) ^ a ≤ (1 + u32) ^ b :=
  pow_le_pow_right₀ (by linarith [u32_nonneg]) hab

/-- `(1+u)^h · (1 - h·u) ≤ 1` for `u ≥ 0` (any `h`). -/
theorem one_add_pow_mul_one_sub_le (u : ℝ) (hu : 0 ≤ u) :
    ∀ h : ℕ, (1 + u) ^ h * (1 - h * u) ≤ 1
  | 0 => by simp
  | h + 1 => by
    have ih := one_add_pow_mul_one_sub_le u hu h
    have hp : 0 ≤ (1 + u) ^ h := pow_nonneg (by linarith) h
    have step : (1 + u) * (1 - ((h + 1 : ℕ) : ℝ) * u) ≤ 1 - h * u := by
      push_cast; nlinarith [sq_nonneg u, mul_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h) (sq_nonneg u)]
    calc (1 + u) ^ (h + 1) * (1 - ((h + 1 : ℕ) : ℝ) * u)
        = (1 + u) ^ h * ((1 + u) * (1 - ((h + 1 : ℕ) : ℝ) * u)) := by ring
      _ ≤ (1 + u) ^ h * (1 - h * u) := mul_le_mul_of_nonneg_left step hp
      _ ≤ 1 := ih

/-- **Higham, Lemma 3.1.** -/
theorem higham_gamma_bound (u : ℝ) (h : ℕ) (hu : 0 ≤ u) (hhu : h * u < 1) :
    (1 + u) ^ h - 1 ≤ h * u / (1 - h * u) := by
  have hpos : 0 < 1 - h * u := by linarith
  rw [le_div_iff₀ hpos]
  have := one_add_pow_mul_one_sub_le u hu h
  nlinarith

theorem higham_gamma_bound_holds : HighamGammaBound := higham_gamma_bound

/-! ## Tree bookkeeping -/

namespace SumTree

theorem exact_zero (x : α → BitVec 32) : (zero : SumTree α).exact x = 0 := by simp [exact, leaves]

theorem exact_leaf (x : α → BitVec 32) (i : α) : (leaf i).exact x = toReal32 (x i) := by
  simp [exact, leaves]

theorem exact_add (x : α → BitVec 32) (l r : SumTree α) :
    (add l r).exact x = l.exact x + r.exact x := by simp [exact, leaves]

theorem sumAbs_add (x : α → BitVec 32) (l r : SumTree α) :
    (add l r).sumAbs x = l.sumAbs x + r.sumAbs x := by simp [sumAbs, leaves]

theorem sumAbs_nonneg (x : α → BitVec 32) (t : SumTree α) : 0 ≤ t.sumAbs x := by
  unfold sumAbs
  exact List.sum_nonneg (by simp)

theorem abs_exact_le_sumAbs (x : α → BitVec 32) : ∀ t : SumTree α, |t.exact x| ≤ t.sumAbs x
  | zero => by simp [exact, sumAbs, leaves]
  | leaf i => by simp [exact, sumAbs, leaves]
  | add l r => by
    rw [exact_add, sumAbs_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_exact_le_sumAbs x l) (abs_exact_le_sumAbs x r))

theorem hasLeaf_eq_false_iff : ∀ t : SumTree α, t.hasLeaf = false ↔ t.leaves = []
  | zero => by simp [hasLeaf, leaves]
  | leaf i => by simp [hasLeaf, leaves]
  | add l r => by
    simp [hasLeaf, leaves, hasLeaf_eq_false_iff l, hasLeaf_eq_false_iff r]

theorem depthNZ_le_depth : ∀ t : SumTree α, t.depthNZ ≤ t.depth
  | zero => le_rfl
  | leaf _ => le_rfl
  | add l r => by
    have := depthNZ_le_depth l
    have := depthNZ_le_depth r
    simp only [depthNZ, depth]
    split_ifs <;> omega

theorem leavesFinite_add {x : α → BitVec 32} {l r : SumTree α} (h : (add l r).LeavesFinite x) :
    l.LeavesFinite x ∧ r.LeavesFinite x :=
  ⟨fun i hi => h i (by simp [leaves, hi]), fun i hi => h i (by simp [leaves, hi])⟩

/-! ## The core induction -/

/-- One exact addition: if `toReal32 b = 0`, `a + b` is `a` in value. -/
theorem fadd32_val_of_right_zero {a b : BitVec 32} (ha : IsFinite32 a) (hb : IsFinite32 b)
    (hr : IsFinite32 (fadd32 a b).1) (hb0 : toReal32 b = 0) :
    toReal32 (fadd32 a b).1 = toReal32 a := by
  have h1 := (fadd32_finite a b ha hb ((fadd32_isFinite_iff a b ha hb).1 hr)).2
  have h2 : toReal32 a + toReal32 b = toReal32 a := by rw [hb0, add_zero]
  rw [h1, h2]; exact roundRNE32_toReal32 a

theorem fadd32_val_of_left_zero {a b : BitVec 32} (ha : IsFinite32 a) (hb : IsFinite32 b)
    (hr : IsFinite32 (fadd32 a b).1) (ha0 : toReal32 a = 0) :
    toReal32 (fadd32 a b).1 = toReal32 b := by
  have h1 := (fadd32_finite a b ha hb ((fadd32_isFinite_iff a b ha hb).1 hr)).2
  have h2 : toReal32 a + toReal32 b = toReal32 b := by rw [ha0, zero_add]
  rw [h1, h2]; exact roundRNE32_toReal32 b

/-- The real-number step at an addition node whose operands both read inputs. -/
theorem node_step (a b sl sr Al Ar δ : ℝ) (dl dr : ℕ)
    (hAl : 0 ≤ Al) (hAr : 0 ≤ Ar) (hsl : |sl| ≤ Al) (hsr : |sr| ≤ Ar) (hδ : |δ| ≤ u32)
    (ea : |a - sl| ≤ ((1 + u32) ^ dl - 1) * Al) (eb : |b - sr| ≤ ((1 + u32) ^ dr - 1) * Ar) :
    |(a + b) * (1 + δ) - (sl + sr)| ≤ ((1 + u32) ^ (max dl dr + 1) - 1) * (Al + Ar) := by
  have hu := u32_nonneg
  obtain ⟨Pl, hPl⟩ : ∃ P, P = (1 + u32) ^ dl := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ P, P = (1 + u32) ^ dr := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ P, P = (1 + u32) ^ (max dl dr + 1) := ⟨_, rfl⟩
  rw [← hPl] at ea; rw [← hPr] at eb; rw [← hQ]
  have hQl : (1 + u32) * Pl ≤ Q := by
    rw [hPl, hQ, ← pow_succ']; exact one_add_u32_pow_mono (by omega)
  have hQr : (1 + u32) * Pr ≤ Q := by
    rw [hPr, hQ, ← pow_succ']; exact one_add_u32_pow_mono (by omega)
  have hal : |a| ≤ Pl * Al := by
    have := abs_sub_abs_le_abs_sub a sl; nlinarith
  have hbr : |b| ≤ Pr * Ar := by
    have := abs_sub_abs_le_abs_sub b sr; nlinarith
  have hab : |a + b| ≤ Pl * Al + Pr * Ar := (abs_add_le a b).trans (add_le_add hal hbr)
  have hdab : |δ * (a + b)| ≤ u32 * (Pl * Al + Pr * Ar) := by
    rw [abs_mul]; exact mul_le_mul hδ hab (abs_nonneg _) hu
  have e : (a + b) * (1 + δ) - (sl + sr) = (a - sl) + (b - sr) + δ * (a + b) := by ring
  rw [e]
  calc |(a - sl) + (b - sr) + δ * (a + b)|
      ≤ |a - sl| + |b - sr| + |δ * (a + b)| :=
        by linarith [abs_add_le (a - sl + (b - sr)) (δ * (a + b)), abs_add_le (a - sl) (b - sr)]
    _ ≤ (Pl - 1) * Al + (Pr - 1) * Ar + u32 * (Pl * Al + Pr * Ar) :=
        by linarith
    _ = ((1 + u32) * Pl - 1) * Al + ((1 + u32) * Pr - 1) * Ar := by ring
    _ ≤ (Q - 1) * Al + (Q - 1) * Ar := by
        apply add_le_add <;> apply mul_le_mul_of_nonneg_right <;> linarith
    _ = (Q - 1) * (Al + Ar) := by ring

theorem eval_zero (x : α → BitVec 32) : (zero : SumTree α).eval x = 0#32 := rfl

theorem eval_add (x : α → BitVec 32) (l r : SumTree α) :
    (add l r).eval x = (fadd32 (l.eval x) (r.eval x)).1 := rfl

theorem exact_of_noLeaf {x : α → BitVec 32} {t : SumTree α} (h : t.hasLeaf = false) :
    t.exact x = 0 ∧ t.sumAbs x = 0 := by
  have hv := (hasLeaf_eq_false_iff t).1 h
  simp [exact, sumAbs, hv]

/-- Core: finite leaves and no overflow ⇒ finite result and
`|ŝ - s| ≤ ((1+u)^depthNZ - 1) · sumAbs`. -/
theorem error_core (x : α → BitVec 32) : ∀ t : SumTree α, t.LeavesFinite x → t.NoOverflow x →
    IsFinite32 (t.eval x) ∧
      |toReal32 (t.eval x) - t.exact x| ≤ ((1 + u32) ^ t.depthNZ - 1) * t.sumAbs x
  | zero, _, _ => by
    rw [eval_zero, exact_zero, toReal32_zero_of 0#32 (by decide)]
    exact ⟨by decide, by simp [sumAbs, leaves]⟩
  | leaf i, hl, _ => by
    refine ⟨hl i (by simp [leaves]), ?_⟩
    simp [eval, exact_leaf, depthNZ]
  | add l r, hl, ho => by
    obtain ⟨hll, hlr⟩ := leavesFinite_add hl
    obtain ⟨hol, hor, hfin⟩ := ho
    obtain ⟨fa, ea⟩ := error_core x l hll hol
    obtain ⟨fb, eb⟩ := error_core x r hlr hor
    refine ⟨hfin, ?_⟩
    rw [eval_add] at hfin ⊢
    rw [exact_add, sumAbs_add]
    by_cases hL : l.hasLeaf = false
    · obtain ⟨hsl0, hAl0⟩ := exact_of_noLeaf (x := x) hL
      have ha0 : toReal32 (l.eval x) = 0 := by
        rw [hsl0, hAl0, mul_zero, sub_zero] at ea; exact abs_nonpos_iff.1 ea
      have hd : (add l r).depthNZ = r.depthNZ := by simp [depthNZ, hL]
      rw [hd, fadd32_val_of_left_zero fa fb hfin ha0, hsl0, hAl0, zero_add, zero_add]
      exact eb
    by_cases hR : r.hasLeaf = false
    · obtain ⟨hsr0, hAr0⟩ := exact_of_noLeaf (x := x) hR
      have hb0 : toReal32 (r.eval x) = 0 := by
        rw [hsr0, hAr0, mul_zero, sub_zero] at eb; exact abs_nonpos_iff.1 eb
      have hd : (add l r).depthNZ = l.depthNZ := by simp [depthNZ, hL, hR]
      rw [hd, fadd32_val_of_right_zero fa fb hfin hb0, hsr0, hAr0, add_zero, add_zero]
      exact ea
    · have hd : (add l r).depthNZ = max l.depthNZ r.depthNZ + 1 := by
        simp only [Bool.not_eq_false] at hL hR
        simp [depthNZ, hL, hR]
      rw [hd]
      obtain ⟨δ, hδ, hv⟩ := fadd32_rel_error _ _ fa fb hfin
      rw [hv]
      exact node_step _ _ _ _ _ _ δ _ _ (sumAbs_nonneg x l) (sumAbs_nonneg x r)
        (abs_exact_le_sumAbs x l) (abs_exact_le_sumAbs x r) hδ ea eb

end SumTree

/-! ## T2-tree -/

theorem sumTree_error_holds : SumTree_Error := by
  intro α x t h hh hl ho
  obtain ⟨hf, he⟩ := SumTree.error_core x t hl ho
  refine ⟨hf, he.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (SumTree.sumAbs_nonneg x t)
  linarith [one_add_u32_pow_mono (a := t.depthNZ) (b := h) hh]

theorem sumTree_errorGamma_holds : SumTree_ErrorGamma := by
  intro α x t h hh hhu hl ho
  refine (sumTree_error_holds x t h hh hl ho).2.trans ?_
  apply mul_le_mul_of_nonneg_right _ (SumTree.sumAbs_nonneg x t)
  exact higham_gamma_bound u32 h u32_nonneg hhu

/-! ## No overflow: sufficient condition over ℝ -/

namespace SumTree

theorem depthNZ_of_noLeaf : ∀ {t : SumTree α}, t.hasLeaf = false → t.depthNZ = 0
  | zero, _ => rfl
  | leaf _, h => by simp [hasLeaf] at h
  | add l r, h => by
    simp only [hasLeaf, Bool.or_eq_false_iff] at h
    simp [depthNZ, h.1, depthNZ_of_noLeaf h.2]

theorem depthNZ_left_le (l r : SumTree α) : l.depthNZ ≤ (add l r).depthNZ := by
  by_cases hL : l.hasLeaf = false
  · rw [depthNZ_of_noLeaf hL]; exact Nat.zero_le _
  by_cases hR : r.hasLeaf = false
  · simp [depthNZ, hL, hR]
  · simp only [Bool.not_eq_false] at hL hR
    simp only [depthNZ, hL, hR]; simp; omega

theorem depthNZ_right_le (l r : SumTree α) : r.depthNZ ≤ (add l r).depthNZ := by
  by_cases hR : r.hasLeaf = false
  · rw [depthNZ_of_noLeaf hR]; exact Nat.zero_le _
  by_cases hL : l.hasLeaf = false
  · simp [depthNZ, hL]
  · simp only [Bool.not_eq_false] at hL hR
    simp only [depthNZ, hL, hR]; simp; omega

/-- `|ŝ| ≤ (1+u)^h · sumAbs` for `h ≥ depthNZ`. -/
theorem abs_eval_le (x : α → BitVec 32) (t : SumTree α) (h : ℕ) (hh : t.depthNZ ≤ h)
    (hl : t.LeavesFinite x) (ho : t.NoOverflow x) :
    |toReal32 (t.eval x)| ≤ (1 + u32) ^ h * t.sumAbs x := by
  have e := (error_core x t hl ho).2
  have hs := abs_exact_le_sumAbs x t
  have hA := sumAbs_nonneg x t
  have hm := one_add_u32_pow_mono (a := t.depthNZ) (b := h) hh
  have := abs_sub_abs_le_abs_sub (toReal32 (t.eval x)) (t.exact x)
  nlinarith

theorem noOverflow_suff (x : α → BitVec 32) (h : ℕ) : ∀ t : SumTree α, t.depthNZ ≤ h →
    t.LeavesFinite x → (1 + u32) ^ h * t.sumAbs x < ovfThreshold32 → t.NoOverflow x
  | zero, _, _, _ => trivial
  | leaf _, _, _, _ => trivial
  | add l r, hh, hl, hb => by
    obtain ⟨hll, hlr⟩ := leavesFinite_add hl
    have hp : 0 ≤ (1 + u32) ^ h := pow_nonneg (by linarith [u32_nonneg]) h
    rw [sumAbs_add] at hb
    have hAl := sumAbs_nonneg x l
    have hAr := sumAbs_nonneg x r
    have hhl : l.depthNZ ≤ h := (depthNZ_left_le l r).trans hh
    have hhr : r.depthNZ ≤ h := (depthNZ_right_le l r).trans hh
    have hol := noOverflow_suff x h l hhl hll (by nlinarith)
    have hor := noOverflow_suff x h r hhr hlr (by nlinarith)
    refine ⟨hol, hor, ?_⟩
    have fa := (error_core x l hll hol).1
    have fb := (error_core x r hlr hor).1
    have ha := abs_eval_le x l h hhl hll hol
    have hb' := abs_eval_le x r h hhr hlr hor
    rw [eval_add, fadd32_isFinite_iff _ _ fa fb, roundRNE32_lt_iff]
    have := abs_add_le (toReal32 (l.eval x)) (toReal32 (r.eval x))
    unfold ovfThreshold32 at hb
    linarith

end SumTree

theorem sumTree_noOverflowSuff_holds : SumTree_NoOverflowSuff :=
  fun x t h hh hl hb => SumTree.noOverflow_suff x h t hh hl hb

/-! ## Coverage -/

theorem sum_map_range (f : ℕ → ℝ) : ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n,
      Finset.sum_range_succ]; simp

theorem sumTree_coverage_holds : SumTree_Coverage := by
  intro n x t hp
  constructor
  · rw [SumTree.exact, (hp.map _).sum_eq, sum_map_range]
  · rw [SumTree.sumAbs, (hp.map _).sum_eq, sum_map_range]

/-! ## Sequential sum (left fold) -/

namespace SumTree

theorem foldTree_nil : (foldTree [] : SumTree α) = zero := rfl

theorem foldTree_append (l : List α) (i : α) :
    foldTree (l ++ [i]) = add (foldTree l) (leaf i) := by
  simp [foldTree, List.foldl_append]

theorem leaves_foldTree (l : List α) : (foldTree l).leaves = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih => rw [foldTree_append]; simp [leaves, ih]

theorem depthNZ_foldTree (l : List α) : (foldTree l).depthNZ = l.length - 1 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [foldTree_append]
    by_cases hl : l = []
    · subst hl; rfl
    · have hL : (foldTree l).hasLeaf = true := by
        by_contra hc
        exact hl (by rw [← leaves_foldTree l]; exact (hasLeaf_eq_false_iff _).1 (by simpa using hc))
      have hlen : 0 < l.length := List.length_pos_iff.2 hl
      simp [depthNZ, hL, hasLeaf, ih]; omega

end SumTree

theorem foldlSum32_append (l : List (BitVec 32)) (b : BitVec 32) :
    foldlSum32 (l ++ [b]) = (fadd32 (foldlSum32 l) b).1 := by
  simp [foldlSum32, List.foldl_append]

theorem eval_foldTree (l : List (BitVec 32)) : (SumTree.foldTree l).eval id = foldlSum32 l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [SumTree.foldTree_append, SumTree.eval_add, ih, foldlSum32_append]; rfl

theorem noOverflow_foldTree_iff (l : List (BitVec 32)) :
    (SumTree.foldTree l).NoOverflow id ↔ ∀ k ≤ l.length, IsFinite32 (foldlSum32 (l.take k)) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp only [SumTree.foldTree_nil, SumTree.NoOverflow, List.length_nil, List.take_nil,
      true_iff]
    intro k _; decide
  | append_singleton l i ih =>
    rw [SumTree.foldTree_append]
    simp only [SumTree.NoOverflow, true_and]
    rw [← SumTree.foldTree_append, eval_foldTree, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_ge k (l.length + 1) with hk' | hk'
      · rw [List.take_append_of_le_length (by omega)]; exact h1 k (by omega)
      · rw [List.take_of_length_le (by simp; omega)]; exact h2
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := h k (by simp; omega)
        rwa [List.take_append_of_le_length hk] at this
      · have := h (l.length + 1) (by simp)
        rwa [List.take_of_length_le (by simp)] at this

theorem leavesFinite_foldTree (l : List (BitVec 32)) (h : ∀ b ∈ l, IsFinite32 b) :
    (SumTree.foldTree l).LeavesFinite id := by
  intro i hi; rw [SumTree.leaves_foldTree] at hi; exact h i hi

theorem exact_foldTree (l : List (BitVec 32)) :
    (SumTree.foldTree l).exact id = (l.map toReal32).sum := by
  simp [SumTree.exact, SumTree.leaves_foldTree]

theorem sumAbs_foldTree (l : List (BitVec 32)) :
    (SumTree.foldTree l).sumAbs id = (l.map fun b => |toReal32 b|).sum := by
  simp [SumTree.sumAbs, SumTree.leaves_foldTree]

/-- **Sequential sum T2** (`foldl_fadd32_error`): finite inputs, finite partial sums ⇒
`|ŝ - s| ≤ ((1+u)^(n-1) - 1) · ∑|xᵢ|`, and `≤ γ_{n-1} · ∑|xᵢ|` when `(n-1)·u < 1`. -/
theorem foldl_fadd32_error (xs : List (BitVec 32)) (hx : ∀ b ∈ xs, IsFinite32 b)
    (hp : ∀ k ≤ xs.length, IsFinite32 (foldlSum32 (xs.take k))) :
    IsFinite32 (foldlSum32 xs) ∧
    |toReal32 (foldlSum32 xs) - (xs.map toReal32).sum| ≤
      ((1 + u32) ^ (xs.length - 1) - 1) * (xs.map fun b => |toReal32 b|).sum ∧
    ((xs.length - 1 : ℕ) * u32 < 1 →
      |toReal32 (foldlSum32 xs) - (xs.map toReal32).sum| ≤
        gamma32 (xs.length - 1) * (xs.map fun b => |toReal32 b|).sum) := by
  have hl := leavesFinite_foldTree xs hx
  have ho := (noOverflow_foldTree_iff xs).2 hp
  have hd : (SumTree.foldTree xs).depthNZ ≤ xs.length - 1 := (SumTree.depthNZ_foldTree xs).le
  have e1 := sumTree_error_holds id (SumTree.foldTree xs) _ hd hl ho
  rw [eval_foldTree, exact_foldTree, sumAbs_foldTree] at e1
  refine ⟨e1.1, e1.2, fun hu => ?_⟩
  have e2 := sumTree_errorGamma_holds id (SumTree.foldTree xs) _ hd hu hl ho
  rwa [eval_foldTree, exact_foldTree, sumAbs_foldTree] at e2

theorem foldl_fadd32_error_holds : Foldl_FAdd32_Error := foldl_fadd32_error

/-- Sufficient condition: finite inputs and `(1+u)^(n-1) · ∑|xᵢ| < 2^128 - 2^103` ⇒ every partial
sum is finite. -/
theorem foldl_fadd32_noOverflow (xs : List (BitVec 32)) (hx : ∀ b ∈ xs, IsFinite32 b)
    (hb : (1 + u32) ^ (xs.length - 1) * (xs.map fun b => |toReal32 b|).sum < ovfThreshold32) :
    ∀ k ≤ xs.length, IsFinite32 (foldlSum32 (xs.take k)) := by
  rw [← sumAbs_foldTree] at hb
  exact (noOverflow_foldTree_iff xs).1 (sumTree_noOverflowSuff_holds id _ _
    (SumTree.depthNZ_foldTree xs).le (leavesFinite_foldTree xs hx) hb)

theorem foldl_fadd32_noOverflowSuff_holds : Foldl_FAdd32_NoOverflowSuff := foldl_fadd32_noOverflow

/-- Walking-skeleton form: finite inputs and `(1+u)^(n-1) · ∑|xᵢ| < 2^128 - 2^103` ⇒ the
sequential sum is finite and within `((1+u)^(n-1) - 1) · ∑|xᵢ|` (and `γ_{n-1} · ∑|xᵢ|`) of the
exact sum. -/
theorem foldl_fadd32_error_of_bound (xs : List (BitVec 32)) (hx : ∀ b ∈ xs, IsFinite32 b)
    (hb : (1 + u32) ^ (xs.length - 1) * (xs.map fun b => |toReal32 b|).sum < ovfThreshold32) :
    IsFinite32 (foldlSum32 xs) ∧
    |toReal32 (foldlSum32 xs) - (xs.map toReal32).sum| ≤
      ((1 + u32) ^ (xs.length - 1) - 1) * (xs.map fun b => |toReal32 b|).sum ∧
    ((xs.length - 1 : ℕ) * u32 < 1 →
      |toReal32 (foldlSum32 xs) - (xs.map toReal32).sum| ≤
        gamma32 (xs.length - 1) * (xs.map fun b => |toReal32 b|).sum) :=
  foldl_fadd32_error xs hx (foldl_fadd32_noOverflow xs hx hb)

end FPLean.Lemmas
