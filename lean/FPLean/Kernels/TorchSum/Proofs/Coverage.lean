import FPLean.Kernels.TorchSum.Spec

/-!
# Coverage: `(schedule v n).leaves` is a permutation of `List.range n`, for all `n`

For every variant with 4 lanes, `ilp = 8`, `tailIlp = 2` (`Variant.IsNeonFamily`: `neon`,
`neonWheel`). Proof through multisets: `msL ps` is the multiset of all leaves of a list of trees;
the cascade, the vector tail, the fold (`take 8` of the result holds all 32 columns' leaves), the
scalar tail and the horizontal sum each add a contiguous range `range' s k`.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open SumTree

/-- Leaves of a tree, as a multiset. -/
def msT (t : SumTree) : Multiset ℕ := (t.leaves : Multiset ℕ)

/-- Leaves of all trees of a list, as a multiset. -/
def msL (l : List SumTree) : Multiset ℕ := (l.map msT).sum

@[simp] theorem msL_nil : msL [] = 0 := rfl
@[simp] theorem msL_cons (t : SumTree) (l : List SumTree) : msL (t :: l) = msT t + msL l := by
  simp [msL]
@[simp] theorem msL_append (a b : List SumTree) : msL (a ++ b) = msL a + msL b := by
  simp [msL]

@[simp] theorem msT_add (a b : SumTree) : msT (.add a b) = msT a + msT b := by
  simp [msT, SumTree.leaves]
@[simp] theorem msT_zero : msT .zero = 0 := rfl
@[simp] theorem msT_leaf (i : ℕ) : msT (.leaf i) = {i} := rfl

@[simp] theorem msT_addOrd (s : Bool) (a b : SumTree) : msT (addOrd s a b) = msT a + msT b := by
  cases s <;> simp [addOrd, add_comm]

theorem msL_take_add_drop (k : ℕ) (l : List SumTree) : msL (l.take k) + msL (l.drop k) = msL l := by
  rw [← msL_append, List.take_append_drop]

theorem range'_add (s a b : ℕ) :
    ((List.range' s a : List ℕ) : Multiset ℕ) + (List.range' (s + a) b : List ℕ) = (List.range' s (a + b) : List ℕ) := by
  rw [Multiset.coe_add]
  congr 1
  simp

theorem range'_add' (s a b t : ℕ) (ht : t = s + a) :
    ((List.range' s a : List ℕ) : Multiset ℕ) + (List.range' t b : List ℕ) = (List.range' s (a + b) : List ℕ) := by
  rw [ht, range'_add]

theorem drop_eq_of_drop8 {p q : List SumTree} (h : p.drop 8 = q.drop 8) (j : ℕ) (hj : 8 ≤ j) :
    p.drop j = q.drop j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← List.drop_drop, h, List.drop_drop]

theorem msL_map_leaf (l : List ℕ) : msL (l.map .leaf) = (l : Multiset ℕ) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

/-! ## Building blocks -/

theorem msL_zeros (w : ℕ) : msL (zeros w) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [zeros, List.replicate_succ] at ih ⊢; exact ih

theorem msL_addVec : ∀ {a b : List SumTree}, a.length = b.length → msL (addVec a b) = msL a + msL b
  | [], [], _ => by simp [addVec]
  | x :: a, y :: b, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := msL_addVec h
    simp only [addVec] at ih ⊢
    simp only [List.zipWith_cons_cons, msL_cons, msT_add, ih]; abel

theorem length_addVec {a b : List SumTree} (h : a.length = b.length) : (addVec a b).length = a.length := by
  simp [addVec, List.length_zipWith, h]

theorem length_rowLeaves (w r : ℕ) : (rowLeaves w r).length = w := by simp [rowLeaves]

theorem msL_rowLeaves (w r : ℕ) : msL (rowLeaves w r) = (List.range' (r * w) w : List ℕ) := by
  have : rowLeaves w r = (List.range' (r * w) w).map .leaf := by
    simp [rowLeaves, List.range'_eq_map_range, Function.comp_def]
  rw [this, msL_map_leaf]

theorem addRows_spec (w : ℕ) : ∀ (acc : List SumTree) (r count : ℕ), acc.length = w →
    (addRows w acc r count).length = w ∧
      msL (addRows w acc r count) = msL acc + (List.range' (r * w) (count * w) : List ℕ)
  | acc, r, 0, h => by simp [addRows, h]
  | acc, r, count + 1, h => by
    simp only [addRows]
    have hl : acc.length = (rowLeaves w r).length := by rw [h, length_rowLeaves]
    obtain ⟨h1, h2⟩ := addRows_spec w (addVec acc (rowLeaves w r)) (r + 1) count
      (by rw [length_addVec hl, h])
    refine ⟨h1, ?_⟩
    rw [h2, msL_addVec hl, msL_rowLeaves, add_assoc, range'_add' _ _ _ _ (by ring),
      show w + count * w = (count + 1) * w by ring]

/-! ## The cascade -/

/-- All four levels have length `w`. -/
def Levels.Len (w : ℕ) (a : Levels) : Prop :=
  a.l0.length = w ∧ a.l1.length = w ∧ a.l2.length = w ∧ a.l3.length = w

/-- Total leaves of the four levels. -/
def Levels.ms (a : Levels) : Multiset ℕ := msL a.l0 + msL a.l1 + msL a.l2 + msL a.l3

theorem promote_spec (w lp i : ℕ) (a : Levels) (h : a.Len w) :
    (promote w lp i a).Len w ∧ (promote w lp i a).ms = a.ms := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hz : (zeros w).length = w := by simp [zeros]
  have e10 : a.l1.length = a.l0.length := by rw [h0, h1]
  have l1' : (addVec a.l1 a.l0).length = w := by rw [length_addVec e10, h1]
  have e21 : a.l2.length = (addVec a.l1 a.l0).length := by rw [l1', h2]
  have l2' : (addVec a.l2 (addVec a.l1 a.l0)).length = w := by rw [length_addVec e21, h2]
  have e32 : a.l3.length = (addVec a.l2 (addVec a.l1 a.l0)).length := by rw [l2', h3]
  have l3' : (addVec a.l3 (addVec a.l2 (addVec a.l1 a.l0))).length = w := by rw [length_addVec e32, h3]
  simp only [promote]
  split_ifs
  · refine ⟨⟨hz, l1', h2, h3⟩, ?_⟩
    simp only [Levels.ms, msL_zeros, msL_addVec e10]; abel
  · refine ⟨⟨hz, hz, l2', h3⟩, ?_⟩
    simp only [Levels.ms, msL_zeros, msL_addVec e10, msL_addVec e21]; abel
  · refine ⟨⟨hz, hz, hz, l3'⟩, ?_⟩
    simp only [Levels.ms, msL_zeros, msL_addVec e10, msL_addVec e21, msL_addVec e32]; abel

theorem blocks_spec (w lp : ℕ) : ∀ (count b : ℕ) (a : Levels), a.Len w →
    (blocks w lp a b count).Len w ∧
      (blocks w lp a b count).ms = a.ms + (List.range' (b * 2 ^ lp * w) (count * 2 ^ lp * w) : List ℕ)
  | 0, b, a, h => by simp [blocks, h]
  | count + 1, b, a, h => by
    simp only [blocks]
    obtain ⟨r1, r2⟩ := addRows_spec w a.l0 (b * 2 ^ lp) (2 ^ lp) h.1
    obtain ⟨p1, p2⟩ := promote_spec w lp ((b + 1) * 2 ^ lp) { a with l0 := addRows w a.l0 (b * 2 ^ lp) (2 ^ lp) }
      ⟨r1, h.2⟩
    obtain ⟨q1, q2⟩ := blocks_spec w lp count (b + 1) _ p1
    refine ⟨q1, ?_⟩
    rw [q2, p2]
    simp only [Levels.ms, r2]
    have := range'_add (b * 2 ^ lp * w) (2 ^ lp * w) (count * 2 ^ lp * w)
    rw [show b * 2 ^ lp * w + 2 ^ lp * w = (b + 1) * 2 ^ lp * w by ring,
      show 2 ^ lp * w + count * 2 ^ lp * w = (count + 1) * 2 ^ lp * w by ring] at this
    rw [← this]; abel

theorem multiRowSum_spec (w size : ℕ) :
    (multiRowSum w size).length = w ∧ msL (multiRowSum w size) = (List.range' 0 (size * w) : List ℕ) := by
  simp only [multiRowSum]
  generalize levelPower size = lp
  have hz : (zeros w).length = w := by simp [zeros]
  obtain ⟨⟨b0, b1, b2, b3⟩, bm⟩ := blocks_spec w lp (size / 2 ^ lp) 0 ⟨zeros w, zeros w, zeros w, zeros w⟩
    ⟨hz, hz, hz, hz⟩
  generalize blocks w lp ⟨zeros w, zeros w, zeros w, zeros w⟩ 0 (size / 2 ^ lp) = a at *
  obtain ⟨r1, r2⟩ := addRows_spec w a.l0 (size / 2 ^ lp * 2 ^ lp) (size - size / 2 ^ lp * 2 ^ lp) b0
  have e1 : (addRows w a.l0 (size / 2 ^ lp * 2 ^ lp) (size - size / 2 ^ lp * 2 ^ lp)).length = a.l1.length := by
    rw [r1, b1]
  have e2 : (addVec (addRows w a.l0 (size / 2 ^ lp * 2 ^ lp) (size - size / 2 ^ lp * 2 ^ lp)) a.l1).length =
      a.l2.length := by rw [length_addVec e1, r1, b2]
  have e3 : (addVec (addVec (addRows w a.l0 (size / 2 ^ lp * 2 ^ lp) (size - size / 2 ^ lp * 2 ^ lp)) a.l1)
      a.l2).length = a.l3.length := by rw [length_addVec e2, length_addVec e1, r1, b3]
  refine ⟨by rw [length_addVec e3, length_addVec e2, length_addVec e1, r1], ?_⟩
  rw [msL_addVec e3, msL_addVec e2, msL_addVec e1, r2]
  simp only [Levels.ms, msL_zeros, zero_add, zero_mul] at bm
  have hle : size / 2 ^ lp * 2 ^ lp ≤ size := Nat.div_mul_le_self size _
  have := range'_add 0 (size / 2 ^ lp * 2 ^ lp * w) ((size - size / 2 ^ lp * 2 ^ lp) * w)
  rw [zero_add, ← Nat.add_mul, Nat.add_sub_cancel' hle] at this
  rw [← this, ← bm]; abel

/-! ## Vector tail, fold, horizontal sum -/

theorem addPrefix_spec (ps : List SumTree) (m base : ℕ) (h : m ≤ ps.length) :
    (addPrefix ps m base).length = ps.length ∧
      msL (addPrefix ps m base) = msL ps + (List.range' base m : List ℕ) := by
  have hl : (ps.take m).length = ((List.range m).map fun c => SumTree.leaf (base + c)).length := by
    simp [h]
  have hmap : (List.range m).map (fun c => SumTree.leaf (base + c)) = (List.range' base m).map .leaf := by
    simp [List.range'_eq_map_range, Function.comp_def]
  refine ⟨?_, ?_⟩
  · simp only [addPrefix, List.length_append, length_addVec hl, List.length_take, List.length_drop]; omega
  · simp only [addPrefix, msL_append]
    rw [msL_addVec hl, hmap, msL_map_leaf, ← msL_take_add_drop m ps]; abel

theorem vecTail_spec (v : Variant) (hv : v.IsNeonFamily) :
    ∀ (ps : List SumTree) (i0 count : ℕ), ps.length = 32 →
      (vecTail v ps i0 count).length = 32 ∧
        msL (vecTail v ps i0 count) = msL ps + (List.range' (i0 * 4) (count * 8) : List ℕ)
  | ps, i0, 0, h => by simp [vecTail, h]
  | ps, i0, count + 1, h => by
    obtain ⟨h1, h2, h3⟩ := hv
    simp only [vecTail, h1, h3]
    obtain ⟨a1, a2⟩ := addPrefix_spec ps (2 * 4) (i0 * 4) (by omega)
    obtain ⟨b1, b2⟩ := vecTail_spec v ⟨h1, h2, h3⟩ _ (i0 + 2) count (by rw [a1, h])
    refine ⟨b1, ?_⟩
    rw [b2, a2, add_assoc, range'_add' _ _ _ _ (by ring), show 2 * 4 + count * 8 = (count + 1) * 8 by ring]

theorem msL_zipWith_addOrd (g : ℕ → SumTree × SumTree → Bool) :
    ∀ (R : List ℕ) (X Y : List SumTree), X.length = Y.length → X.length ≤ R.length →
      msL (R.zipWith (fun c ab => addOrd (g c ab) ab.1 ab.2) (X.zip Y)) = msL X + msL Y
  | _, [], [], _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | c :: R, x :: X, y :: Y, hl, hR => by
    simp only [List.zip_cons_cons, List.zipWith_cons_cons, msL_cons, msT_addOrd]
    rw [msL_zipWith_addOrd g R X Y (by simpa using hl) (by simpa using hR)]; abel

/-- One fold step of `foldAcc` for `k` with `4k + 8 ≤ 32`. -/
theorem foldStep_spec (v : Variant) (hv : v.IsNeonFamily) (k : ℕ) (hk : 4 * k + 8 ≤ 32) (ps : List SumTree)
    (h : ps.length = 32) :
    let ps' := (List.range (v.tailIlp * v.lanes)).zipWith
        (fun c (ab : SumTree × SumTree) => addOrd ((k, c / v.lanes) ∈ v.foldSwapped) ab.1 ab.2)
        ((ps.take (v.tailIlp * v.lanes)).zip ((ps.drop (k * v.lanes)).take (v.tailIlp * v.lanes))) ++
        ps.drop (v.tailIlp * v.lanes)
    ps'.length = 32 ∧ ps'.drop 8 = ps.drop 8 ∧
      msL (ps'.take 8) = msL (ps.take 8) + msL ((ps.drop (4 * k)).take 8) := by
  obtain ⟨h1, h2, h3⟩ := hv
  simp only [h1, h3]
  have hX : (ps.take 8).length = 8 := by simp [h]
  have hY : ((ps.drop (k * 4)).take 8).length = 8 := by simp [h]; omega
  have hZ : ((List.range (2 * 4)).zipWith
      (fun c (ab : SumTree × SumTree) => addOrd (decide ((k, c / 4) ∈ v.foldSwapped)) ab.1 ab.2)
      ((ps.take (2 * 4)).zip ((ps.drop (k * 4)).take (2 * 4)))).length = 8 := by
    simp [List.length_zipWith, h]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, hZ, List.length_drop, h]
  · rw [show (2 * 4 : ℕ) = 8 from rfl] at hZ ⊢
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  · rw [show (2 * 4 : ℕ) = 8 from rfl] at hZ ⊢
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      msL_zipWith_addOrd _ _ _ _ (by rw [hX, hY]) (by simp [hX]), Nat.mul_comm k 4]

theorem foldAcc_spec (v : Variant) (hv : v.IsNeonFamily) (ps : List SumTree) (h : ps.length = 32) :
    msL ((foldAcc v ps).take 8) = msL ps := by
  have hks : (List.range ((v.ilp - 1) / v.tailIlp)).map (fun j => (j + 1) * v.tailIlp) = [2, 4, 6] := by
    rw [hv.2.1, hv.2.2]; rfl
  unfold foldAcc
  rw [hks]
  simp only [List.foldl_cons, List.foldl_nil]
  obtain ⟨a1, a2, a3⟩ := foldStep_spec v hv 2 (by omega) ps h
  generalize (List.range (v.tailIlp * v.lanes)).zipWith _ _ ++ ps.drop (v.tailIlp * v.lanes) = p1 at a1 a2 a3 ⊢
  obtain ⟨b1, b2, b3⟩ := foldStep_spec v hv 4 (by omega) p1 a1
  generalize (List.range (v.tailIlp * v.lanes)).zipWith _ _ ++ p1.drop (v.tailIlp * v.lanes) = p2 at b1 b2 b3 ⊢
  obtain ⟨c1, c2, c3⟩ := foldStep_spec v hv 6 (by omega) p2 b1
  generalize (List.range (v.tailIlp * v.lanes)).zipWith _ _ ++ p2.drop (v.tailIlp * v.lanes) = p3 at c1 c2 c3 ⊢
  rw [c3, b3, a3]
  have d1 : (p1.drop (4 * 4)).take 8 = (ps.drop 16).take 8 := by
    rw [drop_eq_of_drop8 a2 _ (by omega)]
  have d2 : (p2.drop (4 * 6)).take 8 = (ps.drop 24).take 8 := by
    rw [drop_eq_of_drop8 b2 _ (by omega), drop_eq_of_drop8 a2 _ (by omega)]
  rw [d1, d2]
  have e0 := msL_take_add_drop 8 ps
  have e1 := msL_take_add_drop 8 (ps.drop 8)
  have e2 := msL_take_add_drop 8 (ps.drop 16)
  have e3 : (ps.drop 24).take 8 = ps.drop 24 := List.take_of_length_le (by simp [h])
  simp only [List.drop_drop, Nat.reduceAdd] at e1 e2
  rw [e3, show 4 * 2 = 8 from rfl, ← e0, ← e1, ← e2]
  abel

theorem msT_addSeq : ∀ (acc : SumTree) (lo count : ℕ),
    msT (addSeq acc lo count) = msT acc + (List.range' lo count : List ℕ)
  | acc, lo, 0 => by simp [addSeq]
  | acc, lo, count + 1 => by
    simp only [addSeq, msT_addSeq _ (lo + 1) count, msT_add, msT_leaf, List.range'_succ]
    rw [← Multiset.cons_coe, add_assoc, Multiset.singleton_add]

theorem msT_foldl_hsum {f : SumTree → SumTree × ℕ → SumTree}
    (hf : ∀ fa pc, msT (f fa pc) = msT fa + msT pc.1) :
    ∀ (L : List (SumTree × ℕ)) (fa : SumTree), msT (L.foldl f fa) = msT fa + msL (L.map Prod.fst)
  | [], fa => by simp
  | pc :: L, fa => by
    simp only [List.foldl_cons, List.map_cons, msL_cons]
    rw [msT_foldl_hsum hf L, hf, add_assoc]

theorem msT_vecInnerSum (v : Variant) (hv : v.IsNeonFamily) (n : ℕ) :
    msT (vecInnerSum v n) = (List.range' 0 n : List ℕ) := by
  obtain ⟨lanes, ilp, tailIlp, fs, hs⟩ := v
  obtain ⟨h1, h2, h3⟩ := hv
  simp only at h1 h2 h3
  subst h1 h2 h3
  simp only [vecInnerSum]
  have hv' : Variant.IsNeonFamily ⟨4, 8, 2, fs, hs⟩ := ⟨rfl, rfl, rfl⟩
  obtain ⟨m1, m2⟩ := multiRowSum_spec (8 * 4) (n / 4 / 8)
  generalize hnT : (n / 4 - n / 4 / 8 * 8) / 2 = nT
  obtain ⟨t1, t2⟩ := vecTail_spec _ hv' (multiRowSum (8 * 4) (n / 4 / 8)) (n / 4 / 8 * 8) nT m1
  have hf := foldAcc_spec _ hv' _ t1
  have hlen8 : ((foldAcc ⟨4, 8, 2, fs, hs⟩ (vecTail ⟨4, 8, 2, fs, hs⟩ (multiRowSum (8 * 4) (n / 4 / 8))
      (n / 4 / 8 * 8) nT)).take (2 * 4)).length ≤ (List.range (2 * 4)).length := by simp
  rw [msT_foldl_hsum (fun fa pc => msT_addOrd _ _ _), List.map_fst_zip hlen8, show (2 * 4 : ℕ) = 8 from rfl,
    hf, t2, m2, msT_addSeq, msT_zero, zero_add]
  have hle : (n / 4 / 8 * 8 + nT * 2) * 4 ≤ n := by omega
  rw [add_comm, range'_add' 0 _ _ _ (by ring), range'_add' 0 _ _ _ (by ring)]
  congr 3
  omega

theorem rowSum_leaves : ∀ n, 0 < n → n < 4 → (rowSum n).leaves = List.range n
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel

/-- **Coverage.** Every input position `0 … n-1` is read exactly once. -/
theorem schedule_coverage (v : Variant) (hv : v.IsNeonFamily) (n : ℕ) :
    (schedule v n).leaves.Perm (List.range n) := by
  unfold schedule
  split_ifs with h0 h1
  · subst h0; simp [SumTree.leaves]
  · simp only [SumTree.leaves, List.nil_append]
    rw [rowSum_leaves n (by omega) (by rw [hv.1] at h1; exact h1)]
  · simp only [SumTree.leaves, List.nil_append]
    rw [← Multiset.coe_eq_coe, List.range_eq_range']
    exact msT_vecInnerSum v hv n

theorem schedule_coverage_neonWheel_holds : Schedule_Coverage .neonWheel :=
  schedule_coverage _ ⟨rfl, rfl, rfl⟩
theorem schedule_coverage_neon_holds : Schedule_Coverage .neon :=
  schedule_coverage _ ⟨rfl, rfl, rfl⟩

end FPLean.TorchSum
