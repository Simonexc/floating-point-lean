import FPLean.Kernels.TorchSum.Spec

/-!
# The L1 depth lemma: `(schedule v n).depth ≤ depthD n ≤ depthBound n` for all `n`

For every variant with 4 lanes, `ilp = 8`, `tailIlp = 2` (`Variant.IsNeonFamily`: `neon`,
`neonWheel`). Operand order is irrelevant for depth.

Invariant of the cascade (`blocks`), after `c` full blocks of `S = 2^lp` rows: `l0` has depth 0,
`l1 ≤ lvlDepth 1 S (c % S)`, `l2 ≤ lvlDepth 2 S ((c/S) % S)`, `l3 ≤ lvlDepth 3 S (c/S/S)`
(`lvlDepth k S j = 0` if `j = 0`, else `k·S + j`; the level-promotion test `i & (mask << j·lp)` is
turned into `(c+1) mod S` / `⌊(c+1)/S⌋ mod S` by `and_mask_shift`). Then `multiRowSum ≤
cascadeDepth`, the vector tail adds `t`, the fold `3`, the horizontal sum `8` (against the scalar
tail of depth `s`), the store `1`: `depthD`. `depthD_le_depthBound` is pure arithmetic.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open SumTree

/-- Every tree in the list has depth `≤ d`. -/
def DepthLe (d : ℕ) (l : List SumTree) : Prop := ∀ t ∈ l, t.depth ≤ d

theorem DepthLe.mono {d e : ℕ} (h : d ≤ e) {l : List SumTree} (hl : DepthLe d l) : DepthLe e l :=
  fun t ht => (hl t ht).trans h

theorem mem_zipWith_imp {α β γ : Type} {f : α → β → γ} :
    ∀ {l1 : List α} {l2 : List β} {x : γ}, x ∈ List.zipWith f l1 l2 →
      ∃ a ∈ l1, ∃ b ∈ l2, x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, x, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := mem_zipWith_imp h
      exact ⟨a', by simp [ha'], b', by simp [hb'], rfl⟩

theorem depthLe_zeros (w : ℕ) : DepthLe 0 (zeros w) := by
  intro t ht
  simp only [zeros, List.mem_replicate] at ht
  rw [ht.2]; rfl

theorem depthLe_addVec {da db : ℕ} {a b : List SumTree} (ha : DepthLe da a) (hb : DepthLe db b) :
    DepthLe (max da db + 1) (addVec a b) := by
  intro t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_zipWith_imp ht
  have := ha x hx; have := hb y hy
  simp only [SumTree.depth]; omega

theorem depthLe_rowLeaves (w r : ℕ) : DepthLe 0 (rowLeaves w r) := by
  intro t ht
  simp only [rowLeaves, List.mem_map] at ht
  obtain ⟨c, _, rfl⟩ := ht; rfl

theorem depthLe_addRows (w : ℕ) :
    ∀ (acc : List SumTree) (r count : ℕ) {d : ℕ}, DepthLe d acc → DepthLe (d + count) (addRows w acc r count)
  | acc, r, 0, d, h => h
  | acc, r, count + 1, d, h => by
    simp only [addRows]
    exact (depthLe_addRows w _ (r + 1) count (depthLe_addVec h (depthLe_rowLeaves w r))).mono (by omega)

/-! ## Arithmetic of the block counter -/

theorem succ_mod_cases (S c : ℕ) (hS : 0 < S) :
    ((c + 1) % S ≠ 0 ∧ (c + 1) % S = c % S + 1 ∧ (c + 1) / S = c / S) ∨
    ((c + 1) % S = 0 ∧ c % S + 1 = S ∧ (c + 1) / S = c / S + 1) := by
  have hc := Nat.div_add_mod c S
  have hr := Nat.mod_lt c hS
  generalize c / S = q at hc
  generalize c % S = r at hc hr ⊢
  subst hc
  by_cases h : r + 1 < S
  · left
    have e : S * q + r + 1 = S * q + (r + 1) := by ring
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div hS, Nat.div_eq_of_lt h]
    omega
  · right
    have hr1 : r + 1 = S := by omega
    have e : S * q + r + 1 = S * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hS]
    exact ⟨rfl, hr1, rfl⟩

theorem and_mask_shift (i a j : ℕ) : i &&& ((2 ^ a - 1) <<< j) = (i / 2 ^ j % 2 ^ a) <<< j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hk : k ≥ j
  · have : k - j + j = k := Nat.sub_add_cancel hk
    simp [hk, this, Bool.and_comm]
  · simp [hk]

theorem and_mask_shift_ne_zero (i a j : ℕ) :
    i &&& ((2 ^ a - 1) <<< j) ≠ 0 ↔ i / 2 ^ j % 2 ^ a ≠ 0 := by
  rw [and_mask_shift, Nat.shiftLeft_eq]
  constructor
  · intro h h0; exact h (by rw [h0, zero_mul])
  · intro h h0; exact h ((Nat.mul_eq_zero.mp h0).resolve_right (by positivity))

/-! ## The cascade invariant -/

/-- Depth invariant after `c` full blocks of `S` rows (exact level depths). -/
structure LevInv (S c : ℕ) (a : Levels) : Prop where
  h0 : DepthLe 0 a.l0
  h1 : DepthLe (lvlDepth 1 S (c % S)) a.l1
  h2 : DepthLe (lvlDepth 2 S (c / S % S)) a.l2
  h3 : DepthLe (lvlDepth 3 S (c / S / S)) a.l3

theorem levInv_promote (w lp c : ℕ) (a : Levels) (hinv : LevInv (2 ^ lp) c a)
    (l0' : List SumTree) (h0' : DepthLe (2 ^ lp) l0') :
    LevInv (2 ^ lp) (c + 1) (promote w lp ((c + 1) * 2 ^ lp) { a with l0 := l0' }) := by
  have hS : 0 < 2 ^ lp := by positivity
  have hdiv1 : (c + 1) * 2 ^ lp / 2 ^ lp = c + 1 := Nat.mul_div_cancel _ hS
  have hdiv2 : (c + 1) * 2 ^ lp / 2 ^ (2 * lp) = (c + 1) / 2 ^ lp := by
    rw [two_mul, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hS]
  have hc1 : (c + 1) * 2 ^ lp &&& ((2 ^ lp - 1) <<< lp) = 0 ↔ (c + 1) % 2 ^ lp = 0 := by
    rw [← not_iff_not, ← ne_eq, ← ne_eq, and_mask_shift_ne_zero, hdiv1]
  have hc2 : (c + 1) * 2 ^ lp &&& ((2 ^ lp - 1) <<< (2 * lp)) = 0 ↔ (c + 1) / 2 ^ lp % 2 ^ lp = 0 := by
    rw [← not_iff_not, ← ne_eq, ← ne_eq, and_mask_shift_ne_zero, hdiv2]
  simp only [promote, ne_eq, hc1, hc2]
  generalize 2 ^ lp = S at *
  obtain ⟨i0, i1, i2, i3⟩ := hinv
  have n1 : DepthLe (max (lvlDepth 1 S (c % S)) S + 1) (addVec a.l1 l0') := depthLe_addVec i1 h0'
  have hr := Nat.mod_lt c hS
  rcases succ_mod_cases S c hS with ⟨hm, hm', hd⟩ | ⟨hm, hm', hd⟩
  · simp only [hm, not_false_eq_true, ↓reduceIte]
    refine ⟨depthLe_zeros w, ?_, ?_, ?_⟩
    · refine n1.mono ?_
      rw [hm']; simp only [lvlDepth, max_def]; split_ifs <;> first | omega | contradiction
    · simpa [hd] using i2
    · simpa [hd] using i3
  · have n2' : DepthLe (max (lvlDepth 2 S (c / S % S)) (2 * S) + 1) (addVec a.l2 (addVec a.l1 l0')) :=
      (depthLe_addVec i2 n1).mono (by
        have : max (lvlDepth 1 S (c % S)) S + 1 ≤ 2 * S := by simp only [lvlDepth, max_def]; split_ifs <;> omega
        omega)
    have hr2 := Nat.mod_lt (c / S) hS
    rcases succ_mod_cases S (c / S) hS with ⟨hm2, hm2', hd2⟩ | ⟨hm2, hm2', hd2⟩
    · simp only [hm, hd, hm2, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      refine ⟨depthLe_zeros w, (depthLe_zeros w).mono (Nat.zero_le _), ?_, ?_⟩
      · refine n2'.mono ?_
        rw [hd, hm2']; simp only [lvlDepth, max_def]; split_ifs <;> first | omega | contradiction
      · simp only; rw [hd, hd2]; exact i3
    · simp only [hm, hd, hm2, not_true_eq_false, ↓reduceIte]
      refine ⟨depthLe_zeros w, (depthLe_zeros w).mono (Nat.zero_le _), (depthLe_zeros w).mono (Nat.zero_le _), ?_⟩
      simp only; rw [hd, hd2]
      refine (depthLe_addVec i3 n2').mono ?_
      generalize c / S / S = A at *
      generalize c / S % S = B at *
      simp only [lvlDepth, max_def]; split_ifs <;> first | omega | contradiction

theorem levInv_blocks (w lp : ℕ) :
    ∀ (count c : ℕ) (a : Levels), LevInv (2 ^ lp) c a →
      LevInv (2 ^ lp) (c + count) (blocks w lp a c count)
  | 0, c, a, h => h
  | count + 1, c, a, h => by
    simp only [blocks]
    have h0' : DepthLe (2 ^ lp) (addRows w a.l0 (c * 2 ^ lp) (2 ^ lp)) :=
      (depthLe_addRows w a.l0 _ _ h.h0).mono (by omega)
    have := levInv_blocks w lp count (c + 1) _ (levInv_promote w lp c a h _ h0')
    rwa [Nat.add_assoc, Nat.add_comm 1 count] at this

theorem depthLe_multiRowSum (w size : ℕ) : DepthLe (cascadeDepth size) (multiRowSum w size) := by
  simp only [multiRowSum, cascadeDepth]
  generalize levelPower size = lp
  have hS : 0 < 2 ^ lp := by positivity
  have z : ∀ k S, lvlDepth k S (0 % S) = 0 := fun k S => by simp [lvlDepth]
  have init : LevInv (2 ^ lp) 0 ⟨zeros w, zeros w, zeros w, zeros w⟩ :=
    ⟨depthLe_zeros w, (depthLe_zeros w).mono (Nat.zero_le _), (depthLe_zeros w).mono (Nat.zero_le _),
      (depthLe_zeros w).mono (Nat.zero_le _)⟩
  have hb := levInv_blocks w lp (size / 2 ^ lp) 0 _ init
  rw [Nat.zero_add] at hb
  obtain ⟨i0, i1, i2, i3⟩ := hb
  have hl0 := depthLe_addRows w _ (size / 2 ^ lp * 2 ^ lp) (size - size / 2 ^ lp * 2 ^ lp) i0
  have hq : size - size / 2 ^ lp * 2 ^ lp = size % 2 ^ lp := by
    rw [Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
  rw [hq] at hl0 ⊢
  refine (depthLe_addVec (depthLe_addVec (depthLe_addVec hl0 i1) i2) i3).mono ?_
  simp

/-! ## Tails, fold, horizontal sum -/

theorem depthLe_addPrefix {d : ℕ} {ps : List SumTree} (h : DepthLe d ps) (m base : ℕ) :
    DepthLe (d + 1) (addPrefix ps m base) := by
  intro t ht
  simp only [addPrefix, List.mem_append] at ht
  rcases ht with ht | ht
  · have := depthLe_addVec (fun t ht => h t (List.mem_of_mem_take ht))
      (da := d) (db := 0) (b := (List.range m).map fun c => SumTree.leaf (base + c))
      (by intro t ht; simp only [List.mem_map] at ht; obtain ⟨c, _, rfl⟩ := ht; rfl) t ht
    omega
  · exact (h t (List.mem_of_mem_drop ht)).trans (by omega)

theorem depthLe_vecTail (v : Variant) :
    ∀ (ps : List SumTree) (i0 count : ℕ) {d : ℕ}, DepthLe d ps → DepthLe (d + count) (vecTail v ps i0 count)
  | ps, i0, 0, d, h => h
  | ps, i0, count + 1, d, h => by
    simp only [vecTail]
    exact (depthLe_vecTail v _ _ count (depthLe_addPrefix h _ _)).mono (by omega)

theorem depth_addOrd (s : Bool) (a b : SumTree) : (addOrd s a b).depth = max a.depth b.depth + 1 := by
  cases s <;> simp [addOrd, SumTree.depth, Nat.max_comm]

theorem depthLe_foldAcc (v : Variant) {d : ℕ} {ps : List SumTree} (h : DepthLe d ps) :
    DepthLe (d + (v.ilp - 1) / v.tailIlp) (foldAcc v ps) := by
  unfold foldAcc
  generalize hks : (List.range ((v.ilp - 1) / v.tailIlp)).map (fun j => (j + 1) * v.tailIlp) = ks
  have hlen : ks.length = (v.ilp - 1) / v.tailIlp := by rw [← hks]; simp
  rw [← hlen]
  clear hks hlen
  induction ks generalizing ps d with
  | nil => simpa using h
  | cons k ks ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (d := d + 1) ?_).mono (by omega)
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨c, _, ab, hab, rfl⟩ := mem_zipWith_imp ht
      obtain ⟨h1, h2⟩ := List.of_mem_zip hab
      have := h _ (List.mem_of_mem_take h1)
      have := h _ (List.mem_of_mem_drop (List.mem_of_mem_take h2))
      rw [depth_addOrd]; omega
    · exact (h t (List.mem_of_mem_drop ht)).trans (by omega)

theorem depth_addSeq : ∀ (acc : SumTree) (lo count : ℕ), (addSeq acc lo count).depth = acc.depth + count
  | acc, lo, 0 => rfl
  | acc, lo, count + 1 => by
    simp only [addSeq, depth_addSeq _ _ count, SumTree.depth]; omega

theorem depth_foldl_hsum {f : SumTree → SumTree × ℕ → SumTree}
    (hf : ∀ fa pc, (f fa pc).depth = max fa.depth pc.1.depth + 1) {d : ℕ} :
    ∀ (L : List (SumTree × ℕ)) (fa : SumTree), (∀ pc ∈ L, pc.1.depth ≤ d) →
      (L.foldl f fa).depth ≤ max fa.depth d + L.length
  | [], fa, _ => by simp
  | pc :: L, fa, h => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := depth_foldl_hsum hf L (f fa pc) (fun q hq => h q (by simp [hq]))
    have := h pc (by simp)
    rw [hf] at ih
    omega

theorem depth_vecInnerSum (v : Variant) (hv : v.IsNeonFamily) (n : ℕ) :
    4 ≤ n → (vecInnerSum v n).depth + 1 ≤ depthD n := by
  obtain ⟨lanes, ilp, tailIlp, fs, hs⟩ := v
  obtain ⟨h1, h2, h3⟩ := hv
  simp only at h1 h2 h3
  subst h1 h2 h3
  intro h4
  simp only [vecInnerSum]
  have hm32 : n / 4 / 8 = n / 32 := by rw [Nat.div_div_eq_div_mul]
  have hc := depthLe_multiRowSum (8 * 4) (n / 4 / 8)
  generalize hnT : (n / 4 - n / 4 / 8 * 8) / 2 = nT
  have hnT3 : nT ≤ 3 := by omega
  have hs7 : n - (n / 4 / 8 * 8 + nT * 2) * 4 ≤ 7 := by omega
  have ht := depthLe_vecTail ⟨4, 8, 2, fs, hs⟩ _ (n / 4 / 8 * 8) nT hc
  have hf := depthLe_foldAcc ⟨4, 8, 2, fs, hs⟩ ht
  have hh := depth_foldl_hsum (f := fun fa (x : SumTree × ℕ) => addOrd (decide (x.2 ∈ hs)) fa x.1)
    (fun fa pc => depth_addOrd _ _ _)
    ((List.take (2 * 4) (foldAcc ⟨4, 8, 2, fs, hs⟩ (vecTail ⟨4, 8, 2, fs, hs⟩
      (multiRowSum (8 * 4) (n / 4 / 8)) (n / 4 / 8 * 8) nT))).zip (List.range (2 * 4)))
    (addSeq SumTree.zero ((n / 4 / 8 * 8 + nT * 2) * 4) (n - (n / 4 / 8 * 8 + nT * 2) * 4))
    (fun pc hpc => hf _ (List.mem_of_mem_take (List.of_mem_zip hpc).1))
  rw [depth_addSeq] at hh
  refine (Nat.add_le_add_right hh 1).trans ?_
  have hlen : ((List.take (2 * 4) (foldAcc ⟨4, 8, 2, fs, hs⟩ (vecTail ⟨4, 8, 2, fs, hs⟩
      (multiRowSum (8 * 4) (n / 4 / 8)) (n / 4 / 8 * 8) nT))).zip (List.range (2 * 4))).length ≤ 8 := by
    simp only [List.length_zip, List.length_range]; omega
  have hD : depthD n = max (n - (n / 4 / 8 * 8 + nT * 2) * 4) (cascadeDepth (n / 4 / 8) + nT + 3) + 9 := by
    have hn0 : ¬ n = 0 := by omega
    have hn4 : ¬ n < 4 := by omega
    rw [← hnT, hm32]; simp only [depthD, hn0, hn4, ↓reduceIte]
  rw [hD]
  simp only [SumTree.depth]
  omega

theorem depth_rowSum_le : ∀ n, 0 < n → n < 4 → (rowSum n).depth + 1 ≤ depthD n
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel

/-- **L1 depth lemma (closed form).** For every `n`, the schedule's addition depth is at most
`depthD n` (measured equal for all `n ≤ 5000` and sampled larger `n`). -/
theorem schedule_depth_le_depthD (v : Variant) (hv : v.IsNeonFamily) (n : ℕ) :
    (schedule v n).depth ≤ depthD n := by
  unfold schedule
  split_ifs with h0 h1
  · exact Nat.zero_le _
  · have := depth_rowSum_le n (by omega) (by rw [hv.1] at h1; exact h1)
    simp only [SumTree.depth]; omega
  · have := depth_vecInnerSum v hv n (by rw [hv.1] at h1; omega)
    simp only [SumTree.depth]; omega

theorem cascadeDepth_le (m : ℕ) :
    cascadeDepth m ≤ 3 * 2 ^ levelPower m + m / 2 ^ (3 * levelPower m) + 3 := by
  unfold cascadeDepth
  generalize levelPower m = lp
  have hS : 0 < 2 ^ lp := by positivity
  have e3 : m / 2 ^ (3 * lp) = m / 2 ^ lp / 2 ^ lp / 2 ^ lp := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]; ring_nf
  rw [e3]
  have h0 := Nat.mod_lt m hS
  have h1 := Nat.mod_lt (m / 2 ^ lp) hS
  have h2 := Nat.mod_lt (m / 2 ^ lp / 2 ^ lp) hS
  generalize m / 2 ^ lp / 2 ^ lp / 2 ^ lp = A at *
  generalize m / 2 ^ lp / 2 ^ lp % 2 ^ lp = B at *
  generalize m / 2 ^ lp % 2 ^ lp = C at *
  generalize m % 2 ^ lp = Q at *
  generalize 2 ^ lp = S at *
  simp only [lvlDepth, max_def]; split_ifs <;> omega

/-- The closed form is below Astra's bound `3B + ⌊m/B³⌋ + 18` (slack ≥ 2 at the worst `n`). -/
theorem depthD_le_depthBound (n : ℕ) : depthD n ≤ depthBound n := by
  have hc := cascadeDepth_le (n / 32)
  have h48 : 48 ≤ 3 * 2 ^ levelPower (n / 32) := by
    have : 2 ^ 4 ≤ 2 ^ levelPower (n / 32) :=
      Nat.pow_le_pow_right (by norm_num) (by unfold levelPower; omega)
    omega
  unfold depthD depthBound
  generalize cascadeDepth (n / 32) = C at *
  generalize n / 32 / 2 ^ (3 * levelPower (n / 32)) = A at *
  generalize 2 ^ levelPower (n / 32) = S at *
  simp only [max_def]
  split_ifs <;> omega

/-- **L1 depth lemma (Astra's bound).** -/
theorem schedule_depth_le (v : Variant) (hv : v.IsNeonFamily) (n : ℕ) :
    (schedule v n).depth ≤ depthBound n :=
  (schedule_depth_le_depthD v hv n).trans (depthD_le_depthBound n)

theorem neonWheel_isNeonFamily : Variant.neonWheel.IsNeonFamily := ⟨rfl, rfl, rfl⟩
theorem neon_isNeonFamily : Variant.neon.IsNeonFamily := ⟨rfl, rfl, rfl⟩

theorem schedule_depth_neonWheel_holds : Schedule_Depth .neonWheel :=
  schedule_depth_le_depthD _ neonWheel_isNeonFamily
theorem schedule_depth_neon_holds : Schedule_Depth .neon :=
  schedule_depth_le_depthD _ neon_isNeonFamily

end FPLean.TorchSum
