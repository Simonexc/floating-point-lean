-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Cascade.Spec
import FPLean.Spikes.Body.Model

/-!
# Spike B, model level: the cascade invariant step (untrusted, proved)

* `fadd_fold`: one vector `FADD` of accumulator `k` of level `d` with accumulator `k` of level `s`
  is accumulator `k` of `Schedule.addVec d s`, for **any** two levels (the one lemma behind all 24
  promotion `FADD`s; no per-level proof).
* `foldFlags_explicit`, `fold_flags`: the flags of the eight `FADD`s of one level fold, in any of the
  three instruction orders, are `foldFlags`.
* `promote_length`: `promote` keeps every level at 32 columns.
* `blocks_snoc`: the outer-loop invariant step of `Schedule.blocks` read from the end:
  after `b + 1` blocks the levels are `promote` of the levels after `b` blocks with `l0` replaced by
  that block's rows. With `blocks_l0` (`l0` is zero after every promotion), the loop invariant of the
  binary's outer loop is "levels 1–3 hold `blocks … b`, level 0 is dead", for every `b` and every
  level, with no per-level or per-block case.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Cascade

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.VSum FPLean.Spikes.Body

/-! ## One vector `FADD` = one `addVec` column group -/

theorem addVec_getD (d s : List SumTree) (c : Nat) (hd : d.length = 32) (hs : s.length = 32)
    (hc : c < 32) : (addVec d s).getD c .zero = .add (d.getD c .zero) (s.getD c .zero) := by
  simp only [addVec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

theorem addVec_length (d s : List SumTree) (hd : d.length = 32) (hs : s.length = 32) :
    (addVec d s).length = 32 := by
  simp [addVec, hd, hs]

/-- Flags of column `c` of the fold `d + s`. -/
def colFoldFlags (x : Nat → BitVec 32) (d s : List SumTree) (c : Nat) : BitVec 32 :=
  (fpAdd32F ((d.getD c .zero).eval x) ((s.getD c .zero).eval x)).2

theorem fadd_fold (x : Nat → BitVec 32) (d s : List SumTree) (k : Nat) (hd : d.length = 32)
    (hs : s.length = 32) (hk : k < 8) :
    faddV4SResult (accV x d k) (accV x s k) = accV x (addVec d s) k ∧
    faddV4SFlags (accV x d k) (accV x s k) =
      colFoldFlags x d s (4 * k) ||| colFoldFlags x d s (4 * k + 1) |||
        colFoldFlags x d s (4 * k + 2) ||| colFoldFlags x d s (4 * k + 3) := by
  obtain ⟨a0, a1, a2, a3⟩ := lane32_lanes4 fun l => (d.getD (4 * k + l) .zero).eval x
  obtain ⟨b0, b1, b2, b3⟩ := lane32_lanes4 fun l => (s.getD (4 * k + l) .zero).eval x
  unfold accV
  refine ⟨?_, ?_⟩
  · simp only [faddV4SResult]
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    unfold lanes4
    simp only [addVec_getD d s (4 * k + 0) hd hs (by omega), addVec_getD d s (4 * k + 1) hd hs (by omega),
      addVec_getD d s (4 * k + 2) hd hs (by omega), addVec_getD d s (4 * k + 3) hd hs (by omega),
      SumTree.eval, TorchSum.add32, fpAdd32F]
  · simp only [faddV4SFlags]
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    simp only [colFoldFlags, Nat.add_zero]

theorem foldFlags_explicit (x : Nat → BitVec 32) (d s : List SumTree) :
    foldFlags x d s =
      0#32 ||| colFoldFlags x d s 0 ||| colFoldFlags x d s 1 ||| colFoldFlags x d s 2 |||
      colFoldFlags x d s 3 ||| colFoldFlags x d s 4 ||| colFoldFlags x d s 5 ||| colFoldFlags x d s 6 |||
      colFoldFlags x d s 7 ||| colFoldFlags x d s 8 ||| colFoldFlags x d s 9 ||| colFoldFlags x d s 10 |||
      colFoldFlags x d s 11 ||| colFoldFlags x d s 12 ||| colFoldFlags x d s 13 |||
      colFoldFlags x d s 14 ||| colFoldFlags x d s 15 ||| colFoldFlags x d s 16 |||
      colFoldFlags x d s 17 ||| colFoldFlags x d s 18 ||| colFoldFlags x d s 19 |||
      colFoldFlags x d s 20 ||| colFoldFlags x d s 21 ||| colFoldFlags x d s 22 |||
      colFoldFlags x d s 23 ||| colFoldFlags x d s 24 ||| colFoldFlags x d s 25 |||
      colFoldFlags x d s 26 ||| colFoldFlags x d s 27 ||| colFoldFlags x d s 28 |||
      colFoldFlags x d s 29 ||| colFoldFlags x d s 30 ||| colFoldFlags x d s 31 := rfl

/-- The flags of one level fold, eight vector `FADD`s in accumulator order `0, 1, …, 7`
    (the order of all three promotion folds), are `foldFlags`. -/
theorem fold_flags (x : Nat → BitVec 32) (d s : List SumTree) (f : BitVec 32) :
    let F := fun k => colFoldFlags x d s (4 * k) ||| colFoldFlags x d s (4 * k + 1) |||
      colFoldFlags x d s (4 * k + 2) ||| colFoldFlags x d s (4 * k + 3)
    f ||| F 0 ||| F 1 ||| F 2 ||| F 3 ||| F 4 ||| F 5 ||| F 6 ||| F 7 = f ||| foldFlags x d s := by
  intro F
  rw [foldFlags_explicit]
  simp only [F, Nat.reduceMul, Nat.reduceAdd, BitVec.zero_or]
  ac_rfl

/-! ## `promote` and `blocks` -/

theorem zeros_length (w : Nat) : (zeros w).length = w := by simp [zeros]

theorem promote_length (lp i : Nat) (a : Levels) (h0 : a.l0.length = 32) (h1 : a.l1.length = 32)
    (h2 : a.l2.length = 32) (h3 : a.l3.length = 32) :
    (promote 32 lp i a).l0.length = 32 ∧ (promote 32 lp i a).l1.length = 32 ∧
      (promote 32 lp i a).l2.length = 32 ∧ (promote 32 lp i a).l3.length = 32 := by
  have e1 := addVec_length a.l1 a.l0 h1 h0
  have e2 := addVec_length a.l2 _ h2 e1
  have e3 := addVec_length a.l3 _ h3 e2
  unfold promote
  simp only
  split
  · exact ⟨zeros_length 32, e1, h2, h3⟩
  · split
    · exact ⟨zeros_length 32, zeros_length 32, e2, h3⟩
    · exact ⟨zeros_length 32, zeros_length 32, zeros_length 32, e3⟩

/-- One block then its promotion (the body of `Schedule.blocks`). -/
def blockStep (w lp : Nat) (a : Levels) (b : Nat) : Levels :=
  promote w lp ((b + 1) * 2 ^ lp) { a with l0 := addRows w a.l0 (b * 2 ^ lp) (2 ^ lp) }

theorem blocks_succ (w lp : Nat) (a : Levels) (b n : Nat) :
    blocks w lp a b (n + 1) = blocks w lp (blockStep w lp a b) (b + 1) n := rfl

/-- **The invariant step, read from the end.** -/
theorem blocks_snoc (w lp : Nat) :
    ∀ (n : Nat) (a : Levels) (b : Nat),
      blocks w lp a b (n + 1) = blockStep w lp (blocks w lp a b n) (b + n) := by
  intro n
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    rw [blocks_succ, ih, blocks_succ, show b + 1 + n = b + (n + 1) by omega]

theorem promote_l0 (w lp i : Nat) (a : Levels) : (promote w lp i a).l0 = zeros w := by
  unfold promote; simp only; split
  · rfl
  · split <;> rfl

/-- Level 0 is zero at every block boundary (from zero initial levels). -/
theorem blocks_l0 (w lp : Nat) (a : Levels) (ha : a.l0 = zeros w) :
    ∀ (n b : Nat), (blocks w lp a b n).l0 = zeros w := by
  intro n
  induction n generalizing a with
  | zero => intro b; exact ha
  | succ n ih => intro b; exact ih _ (promote_l0 _ _ _ _) _

/-- **The binary's outer-loop invariant step, model side.** If after `b` blocks levels 1–3 are
    `blocks … b` and the block's main loop builds level 0 from zero over rows
    `b·2^lp … (b+1)·2^lp − 1` (`Body.bodyLoop` with `acc = zeros 32`), then the promotion step
    (`PromoteStep`, with `i = (b + 1)·2^lp`) leaves levels 1–3 equal to `blocks … (b + 1)`. -/
theorem cascade_inv_step (lp b : Nat) (a0 : Levels) (ha : a0.l0 = zeros 32) :
    let A := blocks 32 lp a0 0 b
    let a : Levels := { A with l0 := addRows 32 (zeros 32) (b * 2 ^ lp) (2 ^ lp) }
    promote 32 lp ((b + 1) * 2 ^ lp) a = blocks 32 lp a0 0 (b + 1) := by
  intro A a
  rw [blocks_snoc, Nat.zero_add, blockStep]
  show promote 32 lp ((b + 1) * 2 ^ lp) { A with l0 := addRows 32 (zeros 32) (b * 2 ^ lp) (2 ^ lp) } =
    promote 32 lp ((b + 1) * 2 ^ lp) { A with l0 := addRows 32 A.l0 (b * 2 ^ lp) (2 ^ lp) }
  rw [blocks_l0 32 lp a0 ha b 0]

end FPLean.Spikes.Cascade
