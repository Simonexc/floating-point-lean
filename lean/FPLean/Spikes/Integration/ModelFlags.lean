-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.ModelValue
import FPLean.Spikes.Integration.Shape

/-!
# Integration skeleton: the flags half of the model equality (untrusted, proved)

`gmain_eq`: the OR of the flags of the regions' additions in code order (`Gmain E`) is the T1
model's `accFlags .neonWheel o n x`, i.e. `(innerTree …).flags x ||| flags of o ⊕ inner`. Every
addition the regions perform is a node of the final tree and every node of the final tree is one
of them (`colFl`: OR of the trees' flags of a column list; one lemma per model step).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open FPLean.TorchSum FPLean.Spikes.Cascade FPLean.Spikes.Body

variable (x : Nat → BitVec 32)

/-- OR of the flags of the trees of a column list. -/
def colFl : List SumTree → BitVec 32
  | [] => 0#32
  | t :: ts => t.flags x ||| colFl ts

theorem colFl_append (l1 l2 : List SumTree) : colFl x (l1 ++ l2) = colFl x l1 ||| colFl x l2 := by
  induction l1 with
  | nil => simp [colFl]
  | cons t ts ih => simp only [List.cons_append, colFl, ih, BitVec.or_assoc]

theorem adds_foldl (ts : List SumTree) (a : BitVec 32) :
    ts.foldl (fun f t => f ||| topFlag x t) a = a ||| addsFlags x ts := by
  induction ts generalizing a with
  | nil => simp [addsFlags]
  | cons t ts ih =>
    simp only [List.foldl_cons, addsFlags] at ih ⊢
    rw [ih, ih (0#32 ||| topFlag x t)]
    simp only [BitVec.zero_or, BitVec.or_assoc]

theorem adds_cons (t : SumTree) (ts : List SumTree) :
    addsFlags x (t :: ts) = topFlag x t ||| addsFlags x ts := by
  simp only [addsFlags, List.foldl_cons, BitVec.zero_or]
  exact adds_foldl x ts _

theorem adds_nil : addsFlags x [] = 0#32 := rfl

theorem adds_append (l1 l2 : List SumTree) :
    addsFlags x (l1 ++ l2) = addsFlags x l1 ||| addsFlags x l2 := by
  induction l1 with
  | nil => simp [adds_nil]
  | cons t ts ih => rw [List.cons_append, adds_cons, adds_cons, ih, BitVec.or_assoc]

theorem flags_add (l r : SumTree) : (SumTree.add l r).flags x = l.flags x ||| r.flags x ||| topFlag x (.add l r) :=
  rfl

theorem flags_addOrd (s : Bool) (l r : SumTree) :
    (addOrd s l r).flags x = l.flags x ||| r.flags x ||| topFlag x (addOrd s l r) := by
  cases s
  · rfl
  · show (SumTree.add r l).flags x = _
    rw [flags_add, BitVec.or_comm (r.flags x)]
    rfl

/-- (L1) Column-wise addition. -/
theorem colFl_addVec : ∀ (a b : List SumTree), a.length = b.length →
    colFl x (addVec a b) = colFl x a ||| colFl x b ||| addsFlags x (addVec a b)
  | [], [], _ => by simp [addVec, colFl, adds_nil]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    have ih := colFl_addVec xs ys (by simpa using h)
    simp only [addVec, List.zipWith_cons_cons] at ih ⊢
    rw [colFl, ih, adds_cons, flags_add, colFl, colFl]
    ac_rfl

theorem colFl_zeros (n : Nat) : colFl x (zeros n) = 0#32 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros, List.replicate_succ, colFl] at ih ⊢; rw [ih, BitVec.or_zero]; rfl

theorem colFl_map_leaf (l : List Nat) (g : Nat → Nat) :
    colFl x (l.map fun c => SumTree.leaf (g c)) = 0#32 := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, colFl] at ih ⊢; rw [ih, BitVec.or_zero]; rfl

/-! ## The spikes' getD-indexed flag folds as `addsFlags` -/

theorem addVec_eq_map (d s : List SumTree) (n : Nat) (hd : d.length = n) (hs : s.length = n) :
    addVec d s = (List.range n).map fun c => SumTree.add (d.getD c .zero) (s.getD c .zero) := by
  apply List.ext_getElem
  · simp [addVec, hd, hs]
  · intro i h1 h2
    simp only [addVec, List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp [addVec] at h1; omega),
      List.getElem?_eq_getElem (by simp [addVec] at h1; omega)]
    rfl

theorem rowLeaves_getD (r c : Nat) (hc : c < 32) :
    (rowLeaves 32 r).getD c .zero = .leaf (r * 32 + c) := by
  simp [rowLeaves, List.getD_eq_getElem?_getD, hc]

theorem foldFlags_adds (d s : List SumTree) (hd : d.length = 32) (hs : s.length = 32) :
    foldFlags x d s = addsFlags x (addVec d s) := by
  rw [addVec_eq_map d s 32 hd hs, addsFlags, List.foldl_map]
  rfl

theorem rowFlags_adds (acc : List SumTree) (r : Nat) (hl : acc.length = 32) :
    rowFlags x acc r = addsFlags x (addVec acc (rowLeaves 32 r)) := by
  rw [addVec_eq_map acc _ 32 hl (by simp [rowLeaves]), addsFlags, List.foldl_map, rowFlags]
  apply List.foldl_ext
  intro f c hc
  rw [rowLeaves_getD r c (List.mem_range.1 hc)]
  simp only [topFlag, SumTree.eval, Nat.mul_comm r 32]
  rfl

/-! ## (L2) rows, (L3) promotion, (L4) blocks -/

theorem addVec_len (d s : List SumTree) (h : d.length = s.length) : (addVec d s).length = d.length := by
  simp [addVec, h]

theorem colFl_addRows : ∀ (c : Nat) (acc : List SumTree) (r : Nat), acc.length = 32 →
    colFl x (addRows 32 acc r c) = colFl x acc ||| loopFlags x acc r c
  | 0, acc, r, _ => by simp [addRows, loopFlags]
  | c + 1, acc, r, hl => by
    have hl' : (addVec acc (rowLeaves 32 r)).length = 32 := by simp [addVec, rowLeaves, hl]
    rw [addRows, colFl_addRows c _ (r + 1) hl', loopFlags, show addRows 32 acc r 1 =
      addVec acc (rowLeaves 32 r) from rfl, colFl_addVec x _ _ (by simp [rowLeaves, hl]),
      rowFlags_adds x acc r hl, rowLeaves, colFl_map_leaf]
    simp only [BitVec.or_zero, BitVec.or_assoc]

/-- OR of the flags of all four levels. -/
def allF (a : Levels) : BitVec 32 := colFl x a.l0 ||| colFl x a.l1 ||| colFl x a.l2 ||| colFl x a.l3

def LvLen (a : Levels) : Prop :=
  a.l0.length = 32 ∧ a.l1.length = 32 ∧ a.l2.length = 32 ∧ a.l3.length = 32

theorem allF_promote (lp i : Nat) (a : Levels) (h : LvLen a) :
    allF x (promote 32 lp i a) = allF x a ||| promFlags x lp i a := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e1 := colFl_addVec x a.l1 a.l0 (by rw [h1, h0])
  have l1 : (addVec a.l1 a.l0).length = 32 := by rw [addVec_len _ _ (by rw [h1, h0]), h1]
  have e2 := colFl_addVec x a.l2 (addVec a.l1 a.l0) (by rw [h2, l1])
  have l2 : (addVec a.l2 (addVec a.l1 a.l0)).length = 32 := by rw [addVec_len _ _ (by rw [h2, l1]), h2]
  have e3 := colFl_addVec x a.l3 (addVec a.l2 (addVec a.l1 a.l0)) (by rw [h3, l2])
  have f1 := foldFlags_adds x a.l1 a.l0 h1 h0
  have f2 := foldFlags_adds x a.l2 _ h2 l1
  have f3 := foldFlags_adds x a.l3 _ h3 l2
  unfold promote promFlags allF
  simp only
  split
  · simp only [colFl_zeros]; rw [e1, f1]; ac_rfl
  · split
    · simp only [colFl_zeros]; rw [e2, e1, f1, f2]; ac_rfl
    · simp only [colFl_zeros]; rw [e3, e2, e1, f1, f2, f3]; ac_rfl

theorem allF_blocks (E : Env) : ∀ (c : Nat) (a : Levels) (b : Nat), a.l0 = zeros 32 → LvLen a →
    allF E.x (blocks 32 E.lp a b c) = allF E.x a ||| blkF E a b c
  | 0, a, b, _, _ => by simp [blocks, blkF]
  | c + 1, a, b, hz, hl => by
    obtain ⟨h0, h1, h2, h3⟩ := hl
    have hr : (blkRows E b a).l0.length = 32 := addRows_len _ _ _ h0
    have hlr : LvLen (blkRows E b a) := ⟨hr, h1, h2, h3⟩
    obtain ⟨p0, p1, p2, p3⟩ := promote_length E.lp ((b + 1) * E.S) (blkRows E b a) hr h1 h2 h3
    have ih := allF_blocks E c (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a)) (b + 1)
      (promote_l0 _ _ _ _) ⟨p0, p1, p2, p3⟩
    show allF E.x (blocks 32 E.lp (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a)) (b + 1) c) = _
    rw [ih, allF_promote _ _ _ _ hlr, blkF]
    have e : allF E.x (blkRows E b a) = allF E.x a ||| loopFlags E.x (zeros 32) (b * E.S) E.S := by
      simp only [allF, blkRows]
      rw [colFl_addRows _ _ _ _ h0, hz, colFl_zeros]
      ac_rfl
    rw [e]
    ac_rfl

/-! ## (L5) combine, (L6) vector tail, (L9) scalar tail -/

theorem colFl_combine (l0 : List SumTree) (a : Levels) (h0 : l0.length = 32) (h : LvLen a) :
    colFl x (combine l0 a) =
      colFl x l0 ||| colFl x a.l1 ||| colFl x a.l2 ||| colFl x a.l3 ||| combFlags x l0 a := by
  obtain ⟨_, h1, h2, h3⟩ := h
  have l1 : (addVec l0 a.l1).length = 32 := by rw [addVec_len _ _ (by rw [h0, h1]), h0]
  have l2 : (addVec (addVec l0 a.l1) a.l2).length = 32 := by rw [addVec_len _ _ (by rw [l1, h2]), l1]
  unfold combFlags combine
  rw [colFl_addVec x _ _ (by rw [l2, h3]), colFl_addVec x _ _ (by rw [l1, h2]),
    colFl_addVec x _ _ (by rw [h0, h1])]
  ac_rfl

theorem addPrefix_len (ps : List SumTree) (m b : Nat) (h : m ≤ ps.length) :
    (addPrefix ps m b).length = ps.length := by
  simp [addPrefix, addVec]; omega

theorem colFl_take_drop (ps : List SumTree) (n : Nat) :
    colFl x ps = colFl x (ps.take n) ||| colFl x (ps.drop n) := by
  conv_lhs => rw [← List.take_append_drop n ps]
  exact colFl_append x _ _

theorem colFl_addPrefix (ps : List SumTree) (b : Nat) (h : 8 ≤ ps.length) :
    colFl x (addPrefix ps 8 b) = colFl x ps ||| addsFlags x ((addPrefix ps 8 b).take 8) := by
  have hl : (addVec (ps.take 8) ((List.range 8).map fun c => SumTree.leaf (b + c))).length = 8 := by
    simp [addVec]; omega
  have ht : (addPrefix ps 8 b).take 8 = addVec (ps.take 8) ((List.range 8).map fun c => SumTree.leaf (b + c)) := by
    unfold addPrefix
    rw [List.take_append_of_le_length (le_of_eq hl.symm), List.take_of_length_le (le_of_eq hl)]
  rw [ht, colFl_take_drop x ps 8]
  unfold addPrefix
  rw [colFl_append, colFl_addVec x _ _ (by simp; omega), colFl_map_leaf]
  simp only [BitVec.or_zero]
  ac_rfl

theorem vecTail_len : ∀ (ps : List SumTree) (i cnt : Nat), 8 ≤ ps.length →
    (vecTail .neonWheel ps i cnt).length = ps.length
  | _, _, 0, _ => rfl
  | ps, i, cnt + 1, h => by
    show (vecTail .neonWheel (addPrefix ps 8 (i * 4)) (i + 2) cnt).length = _
    rw [vecTail_len _ _ _ (by rw [addPrefix_len _ _ _ h]; exact h), addPrefix_len _ _ _ h]

theorem colFl_vecTail : ∀ (cnt : Nat) (ps : List SumTree) (i : Nat), 8 ≤ ps.length →
    colFl x (vecTail .neonWheel ps i cnt) = colFl x ps ||| vtFlags x ps i cnt
  | 0, ps, i, _ => by simp [vecTail, vtFlags]
  | cnt + 1, ps, i, h => by
    have e : vecTail .neonWheel ps i 1 = addPrefix ps 8 (i * 4) := rfl
    show colFl x (vecTail .neonWheel (addPrefix ps 8 (i * 4)) (i + 2) cnt) = _
    rw [colFl_vecTail cnt _ _ (by rw [addPrefix_len _ _ _ h]; exact h), vtFlags, e,
      colFl_addPrefix x ps _ h]
    ac_rfl

theorem flags_addSeq : ∀ (cnt : Nat) (acc : SumTree) (lo : Nat),
    (addSeq acc lo cnt).flags x = acc.flags x ||| seqFlags x acc lo cnt
  | 0, acc, lo => by simp [addSeq, seqFlags]
  | cnt + 1, acc, lo => by
    rw [addSeq, flags_addSeq cnt, seqFlags, flags_add]
    simp only [SumTree.flags, BitVec.or_zero]
    ac_rfl

/-! ## (L7) accumulator fold, (L8) horizontal reduction -/

theorem foldAcc_eq (ps : List SumTree) :
    foldAcc .neonWheel ps = foldStep (foldStep (foldStep ps 2) 4) 6 := rfl

theorem colFl_zipOrd (sw : Nat → Bool) : ∀ (cs : List Nat) (A B : List SumTree),
    A.length = B.length → cs.length = A.length →
    colFl x (cs.zipWith (fun c (ab : SumTree × SumTree) => addOrd (sw c) ab.1 ab.2) (A.zip B)) =
      colFl x A ||| colFl x B |||
        addsFlags x (cs.zipWith (fun c (ab : SumTree × SumTree) => addOrd (sw c) ab.1 ab.2) (A.zip B))
  | [], [], [], _, _ => by simp [colFl, adds_nil]
  | c :: cs, a :: xs, b :: ys, h1, h2 => by
    have ih := colFl_zipOrd sw cs xs ys (by simpa using h1) (by simpa using h2)
    simp only [List.zip_cons_cons, List.zipWith_cons_cons] at ih ⊢
    rw [colFl, ih, adds_cons, flags_addOrd, colFl, colFl]
    ac_rfl
  | [], _ :: _, _, _, h2 => by simp at h2
  | _ :: _, [], _, _, h2 => by simp at h2
  | _, [], _ :: _, h1, _ => by simp at h1
  | _, _ :: _, [], h1, _ => by simp at h1

theorem foldStep_parts (ps : List SumTree) (k : Nat) (h : ps.length = 32) (hk : k * 4 + 8 ≤ 32) :
    (foldStep ps k).take 8 = (List.range 8).zipWith
      (fun c (ab : SumTree × SumTree) => addOrd ((k, c / 4) ∈ Variant.neonWheel.foldSwapped) ab.1 ab.2)
      ((ps.take 8).zip ((ps.drop (k * 4)).take 8)) ∧
    (foldStep ps k).drop 8 = ps.drop 8 ∧ (foldStep ps k).length = 32 ∧
    colFl x ((foldStep ps k).take 8) =
      colFl x (ps.take 8) ||| colFl x ((ps.drop (k * 4)).take 8) ||| addsFlags x ((foldStep ps k).take 8) := by
  have hl : ((List.range 8).zipWith
      (fun c (ab : SumTree × SumTree) => addOrd ((k, c / 4) ∈ Variant.neonWheel.foldSwapped) ab.1 ab.2)
      ((ps.take 8).zip ((ps.drop (k * 4)).take 8))).length = 8 := by
    simp [List.length_zipWith, List.length_zip]; omega
  have e1 : (foldStep ps k).take 8 = (List.range 8).zipWith
      (fun c (ab : SumTree × SumTree) => addOrd ((k, c / 4) ∈ Variant.neonWheel.foldSwapped) ab.1 ab.2)
      ((ps.take 8).zip ((ps.drop (k * 4)).take 8)) := by
    unfold foldStep
    rw [List.take_append_of_le_length (le_of_eq hl.symm), List.take_of_length_le (le_of_eq hl)]
  have e2 : (foldStep ps k).drop 8 = ps.drop 8 := by
    unfold foldStep
    exact List.drop_left' hl
  refine ⟨e1, e2, ?_, ?_⟩
  · unfold foldStep; rw [List.length_append, hl]; simp; omega
  · rw [e1, colFl_zipOrd x _ _ _ _ (by simp; omega) (by simp; omega)]

theorem colFl_foldAcc (ps : List SumTree) (h : ps.length = 32) :
    colFl x ((foldAcc .neonWheel ps).take 8) = colFl x ps ||| foldFlags3 x ps := by
  obtain ⟨_, d1, l1, c1⟩ := foldStep_parts x ps 2 h (by decide)
  obtain ⟨_, d2, l2, c2⟩ := foldStep_parts x (foldStep ps 2) 4 l1 (by decide)
  obtain ⟨_, _, _, c3⟩ := foldStep_parts x (foldStep (foldStep ps 2) 4) 6 l2 (by decide)
  have dd : ∀ (l : List SumTree) (j : Nat), 8 ≤ j → l.drop j = (l.drop 8).drop (j - 8) := by
    intro l j hj; rw [List.drop_drop]; congr 1; omega
  have q2 : ((foldStep ps 2).drop (4 * 4)).take 8 = ((ps.drop 8).drop 8).take 8 := by
    rw [dd _ 16 (by decide), d1]
  have q3 : ((foldStep (foldStep ps 2) 4).drop (6 * 4)).take 8 = (((ps.drop 8).drop 8).drop 8).take 8 := by
    rw [dd _ 24 (by decide), d2, d1, List.drop_drop, List.drop_drop, List.drop_drop]
  have q1 : (ps.drop (2 * 4)).take 8 = (ps.drop 8).take 8 := rfl
  rw [foldAcc_eq, c3, q3, c2, q2, c1, q1, foldFlags3]
  have l3 : (((ps.drop 8).drop 8).drop 8).length = 8 := by simp; omega
  rw [colFl_take_drop x ps 8, colFl_take_drop x (ps.drop 8) 8, colFl_take_drop x ((ps.drop 8).drop 8) 8,
    List.take_of_length_le (le_of_eq l3)]
  ac_rfl

theorem flags_hsum (ps : List SumTree) (fa : SumTree) (h : 8 ≤ ps.length) :
    (hsum ps fa).flags x = colFl x (ps.take 8) ||| fa.flags x ||| hsumFlags x ps fa := by
  match ps, h with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: rest, _ =>
    simp only [hsum, hsumFlags, List.take, List.range, List.range.loop, List.zip_cons_cons,
      List.zip_nil_left, List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      adds_cons, adds_nil, colFl, flags_addOrd]
    simp only [BitVec.or_zero]
    ac_rfl

/-! ## Assembly -/

theorem blocks_len (lp : Nat) : ∀ (c : Nat) (a : Levels) (b : Nat), LvLen a →
    LvLen (blocks 32 lp a b c)
  | 0, _, _, h => h
  | c + 1, a, b, ⟨h0, h1, h2, h3⟩ => by
    have hr : (addRows 32 a.l0 (b * 2 ^ lp) (2 ^ lp)).length = 32 := addRows_len _ _ _ h0
    obtain ⟨p0, p1, p2, p3⟩ := promote_length lp ((b + 1) * 2 ^ lp)
      { a with l0 := addRows 32 a.l0 (b * 2 ^ lp) (2 ^ lp) } hr h1 h2 h3
    exact blocks_len lp c _ _ ⟨p0, p1, p2, p3⟩

theorem innerTree_eq (E : Env) (hv : E.Valid) :
    innerTree .neonWheel E.n =
      hsum (foldAcc .neonWheel (ps1 E (combine (l0L E (E.nb * E.S)) (blocks 32 E.lp lv0 0 E.nb)))) (faT E) := by
  have h4 : ¬ E.n < 4 := by have := hv.1; omega
  have hm : E.n / 4 / 8 = E.m := by simp only [Env.m, Nat.div_div_eq_div_mul]
  have hl0 : (blocks 32 (levelPower E.m) ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0
      (E.m / 2 ^ levelPower E.m)).l0 = zeros 32 := blocks_l0 _ _ _ rfl _ _
  simp only [ps1, l0L, faT, innerTree]
  simp only [show ¬ E.n < Variant.neonWheel.lanes from h4, ↓reduceIte]
  simp only [vecInnerSum, multiRowSum, Variant.neonWheel, Variant.neon]
  simp only [hm, hl0]
  have h8 : 8 * E.m = E.m * 8 := Nat.mul_comm _ _
  have e1 : 4 * (E.m * 8 + 2 * ((E.n / 4 - E.m * 8) / 2)) =
      (E.m * 8 + (E.n / 4 - E.m * 8) / 2 * 2) * 4 := by ring
  simp only [hsum, combine, Env.iv, Env.nT, Env.q, Env.nb, Env.S, Env.lp, lv0, h8, e1]
  rfl

/-- **The flags half of the model equality.** -/
theorem gmain_eq (E : Env) (hv : E.Valid) : Gmain E = accFlags .neonWheel E.o E.n E.x := by
  set A := blocks 32 E.lp lv0 0 E.nb with hA
  have hAl : LvLen A := blocks_len _ _ _ _ ⟨by simp [lv0, zeros], by simp [lv0, zeros],
    by simp [lv0, zeros], by simp [lv0, zeros]⟩
  have hA0 : A.l0 = zeros 32 := blocks_l0 _ _ _ rfl _ _
  have hL : (l0L E (E.nb * E.S)).length = 32 := addRows_len _ _ _ (by simp [zeros])
  set C := combine (l0L E (E.nb * E.S)) A with hC
  have hCl : C.length = 32 := by
    obtain ⟨_, h1, h2, h3⟩ := hAl
    simp [hC, combine, addVec, hL, h1, h2, h3]
  set P := ps1 E C with hP
  have hPl : P.length = 32 := by rw [hP, ps1, vecTail_len _ _ _ (by omega), hCl]
  have hFl : 8 ≤ (foldAcc .neonWheel P).length := by
    rw [foldAcc_eq]
    obtain ⟨_, _, l1, _⟩ := foldStep_parts E.x P 2 hPl (by decide)
    obtain ⟨_, _, l2, _⟩ := foldStep_parts E.x _ 4 l1 (by decide)
    obtain ⟨_, _, l3, _⟩ := foldStep_parts E.x _ 6 l2 (by decide)
    omega
  have hblk : colFl E.x A.l1 ||| colFl E.x A.l2 ||| colFl E.x A.l3 = blkF E lv0 0 E.nb := by
    have := allF_blocks E E.nb lv0 0 rfl ⟨by simp [lv0, zeros], by simp [lv0, zeros],
      by simp [lv0, zeros], by simp [lv0, zeros]⟩
    rw [← hA] at this
    simp only [allF, hA0, colFl_zeros, lv0, BitVec.zero_or] at this
    rw [this]
    rfl
  rw [accFlags, innerTree_eq E hv, ← hA, ← hC, ← hP, flags_hsum E.x _ _ hFl, colFl_foldAcc E.x _ hPl,
    hP, ps1, colFl_vecTail E.x _ _ _ (by omega), ← ps1, ← hP, hC,
    colFl_combine E.x _ _ hL hAl, l0L, colFl_addRows E.x _ _ _ (by simp [zeros]), colFl_zeros,
    ← l0L, ← hC, faT, flags_addSeq]
  simp only [Gmain, Gleft, Gvt, Gfold, ← hA, ← hC, ← hP, faT, addFlag, ← hblk]
  simp only [SumTree.flags, BitVec.zero_or]
  ac_rfl

end FPLean.Spikes.Integration
