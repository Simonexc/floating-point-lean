-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Spec
import FPLean.Spikes.VSum.Lemmas
import FPLean.Spikes.VSum.Glue

/-!
# Spike A: the vector `FADD` on accumulator `k` is one `Schedule.addRows` row step (untrusted, proved)

* `fadd_accV`: lane-wise, `FADD (accV acc k) (rowV r k)` is accumulator `k` of
  `addRows 32 acc r 1` (the model's level-0 update for one row, `Schedule.lean`).
* `rowFlags_eq`: the OR of the eight vector `FADD`s' flags, in the body's instruction order, is
  `rowFlags` (the column-order OR of the 32 lane additions).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Body

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.VSum

theorem lane32_lanes4 (f : Nat → BitVec 32) :
    lane32 (lanes4 f) 0 = f 0 ∧ lane32 (lanes4 f) 1 = f 1 ∧ lane32 (lanes4 f) 2 = f 2 ∧
      lane32 (lanes4 f) 3 = f 3 :=
  lane32_append4 _ _ _ _

/-- Column `c < 32` of one model row step. -/
theorem addRows_one_getD (acc : List SumTree) (r c : Nat) (hl : acc.length = 32) (hc : c < 32) :
    (addRows 32 acc r 1).getD c .zero = .add (acc.getD c .zero) (.leaf (32 * r + c)) := by
  simp only [addRows, addVec, rowLeaves]
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_map, List.getElem?_range hc,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp [Nat.mul_comm r 32]

/-- Flags of lane addition `c`. -/
def colFlags (x : Nat → BitVec 32) (acc : List SumTree) (r c : Nat) : BitVec 32 :=
  (fpAdd32F ((acc.getD c .zero).eval x) (x (32 * r + c))).2

theorem fadd_accV (x : Nat → BitVec 32) (acc : List SumTree) (r k : Nat) (hl : acc.length = 32)
    (hk : k < 8) :
    faddV4SResult (accV x acc k) (rowV x r k) = accV x (addRows 32 acc r 1) k ∧
    faddV4SFlags (accV x acc k) (rowV x r k) =
      colFlags x acc r (4 * k) ||| colFlags x acc r (4 * k + 1) ||| colFlags x acc r (4 * k + 2) |||
        colFlags x acc r (4 * k + 3) := by
  obtain ⟨a0, a1, a2, a3⟩ := lane32_lanes4 fun l => (acc.getD (4 * k + l) .zero).eval x
  obtain ⟨b0, b1, b2, b3⟩ := lane32_append22 (x (32 * r + 4 * k + 3)) (x (32 * r + 4 * k + 2))
    (x (32 * r + 4 * k + 1)) (x (32 * r + 4 * k + 0))
  unfold accV rowV lanes22
  refine ⟨?_, ?_⟩
  · simp only [faddV4SResult, a0, a1, a2, a3, b0, b1, b2, b3]
    unfold lanes4
    simp only [addRows_one_getD acc r (4 * k + 0) hl (by omega),
      addRows_one_getD acc r (4 * k + 1) hl (by omega), addRows_one_getD acc r (4 * k + 2) hl (by omega),
      addRows_one_getD acc r (4 * k + 3) hl (by omega), SumTree.eval, TorchSum.add32, fpAdd32F,
      Nat.add_assoc]
  · simp only [faddV4SFlags]
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    simp only [colFlags, Nat.add_zero, Nat.add_assoc]

theorem rowFlags_unfold (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat) :
    rowFlags x acc r = (List.range 32).foldl (fun f c => f ||| colFlags x acc r c) 0#32 := rfl

/-- `rowFlags` as an explicit OR of its 32 column flags. -/
theorem rowFlags_explicit (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat) :
    rowFlags x acc r =
      0#32 ||| colFlags x acc r 0 ||| colFlags x acc r 1 ||| colFlags x acc r 2 ||| colFlags x acc r 3 |||
      colFlags x acc r 4 ||| colFlags x acc r 5 ||| colFlags x acc r 6 ||| colFlags x acc r 7 |||
      colFlags x acc r 8 ||| colFlags x acc r 9 ||| colFlags x acc r 10 ||| colFlags x acc r 11 |||
      colFlags x acc r 12 ||| colFlags x acc r 13 ||| colFlags x acc r 14 ||| colFlags x acc r 15 |||
      colFlags x acc r 16 ||| colFlags x acc r 17 ||| colFlags x acc r 18 ||| colFlags x acc r 19 |||
      colFlags x acc r 20 ||| colFlags x acc r 21 ||| colFlags x acc r 22 ||| colFlags x acc r 23 |||
      colFlags x acc r 24 ||| colFlags x acc r 25 ||| colFlags x acc r 26 ||| colFlags x acc r 27 |||
      colFlags x acc r 28 ||| colFlags x acc r 29 ||| colFlags x acc r 30 ||| colFlags x acc r 31 := rfl

/-- **The body's flags.** The OR of the eight vector `FADD`s' flags in instruction order
    (accumulators `0, 1, 2, 4, 5, 3, 6, 7`) is `rowFlags`. -/
theorem body_flags (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat) :
    let F := fun k => colFlags x acc r (4 * k) ||| colFlags x acc r (4 * k + 1) |||
      colFlags x acc r (4 * k + 2) ||| colFlags x acc r (4 * k + 3)
    0#32 ||| F 0 ||| F 1 ||| F 2 ||| F 4 ||| F 5 ||| F 3 ||| F 6 ||| F 7 = rowFlags x acc r := by
  intro F
  rw [rowFlags_explicit]
  simp only [F, Nat.reduceMul, Nat.reduceAdd]
  ac_rfl

end FPLean.Spikes.Body
