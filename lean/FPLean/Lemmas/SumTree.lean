-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import FPLean.Bridge.SpecFAdd32

/-!
# Generic binary32 summation trees (layer L2)

A `SumTree α` fixes the order of binary32 additions over inputs labelled by `α`: `zero` is the
constant `+0.0f`, `leaf i` reads input `i`, `add l r` is `fadd32 l r` (left operand first, AlphaProof
Code's `fpAdd fpFormat32 .RNE`, `FPCR = 0`).

The constructors, `eval`, `depth`, `hasLeaf`, `depthNZ` and `leaves` mirror
`FPLean.TorchSum.SumTree` (`Kernels/TorchSum/Schedule.lean`, which has `α = Nat`) clause by clause, so
a conversion is a structural map whose `eval`/`depth`/`depthNZ`/`leaves` lemmas are each one
induction with `rfl` cases.

Real-valued quantities: `exact x t` is the exact real sum of the leaves (with multiplicity),
`sumAbs x t` is `∑ |leaf|` (with multiplicity).
-/

namespace FPLean.Lemmas

open FPLean.Bridge

/-- The order of binary32 additions over inputs labelled by `α`. -/
inductive SumTree (α : Type) where
  | zero
  | leaf (i : α)
  | add (l r : SumTree α)
  deriving Repr, Inhabited

namespace SumTree

variable {α : Type}

/-- Evaluate with binary32 RNE addition; `x i` is the bit pattern of input `i`. -/
def eval (x : α → BitVec 32) : SumTree α → BitVec 32
  | zero => 0#32
  | leaf i => x i
  | add l r => (fadd32 (eval x l) (eval x r)).1

/-- Addition depth: the longest chain of additions from a leaf (or `zero`) to the root. -/
def depth : SumTree α → ℕ
  | zero => 0
  | leaf _ => 0
  | add l r => max l.depth r.depth + 1

/-- Whether the tree reads any input. -/
def hasLeaf : SumTree α → Bool
  | zero => false
  | leaf _ => true
  | add l r => l.hasLeaf || r.hasLeaf

/-- Depth not counting additions where one operand reads no input (such an addition adds an exact
zero and is exact in value). -/
def depthNZ : SumTree α → ℕ
  | zero => 0
  | leaf _ => 0
  | add l r =>
    if !l.hasLeaf then r.depthNZ
    else if !r.hasLeaf then l.depthNZ
    else max l.depthNZ r.depthNZ + 1

/-- Input labels read, left to right, with multiplicity. -/
def leaves : SumTree α → List α
  | zero => []
  | leaf i => [i]
  | add l r => l.leaves ++ r.leaves

/-- Exact real sum of the leaves (with multiplicity). -/
noncomputable def exact (x : α → BitVec 32) (t : SumTree α) : ℝ :=
  (t.leaves.map fun i => toReal32 (x i)).sum

/-- `∑ |leaf|` over the leaves (with multiplicity). -/
noncomputable def sumAbs (x : α → BitVec 32) (t : SumTree α) : ℝ :=
  (t.leaves.map fun i => |toReal32 (x i)|).sum

/-- Every input read by the tree is finite. -/
def LeavesFinite (x : α → BitVec 32) (t : SumTree α) : Prop :=
  ∀ i ∈ t.leaves, IsFinite32 (x i)

/-- Every addition node of the evaluated tree has a finite result (no overflow anywhere). -/
def NoOverflow (x : α → BitVec 32) : SumTree α → Prop
  | zero => True
  | leaf _ => True
  | add l r => NoOverflow x l ∧ NoOverflow x r ∧ IsFinite32 (eval x (add l r))

/-- The left-fold tree `(((t0 + i₀) + i₁) + …)` with `t0 = zero`. -/
def foldTree (l : List α) : SumTree α :=
  l.foldl (fun t i => add t (leaf i)) zero

end SumTree

/-- Sequential binary32 sum `(((+0 + x₀) + x₁) + …)`: the 1-accumulator scalar loop. -/
def foldlSum32 (xs : List (BitVec 32)) : BitVec 32 :=
  xs.foldl (fun acc b => (fadd32 acc b).1) 0#32

/-- Unit roundoff of binary32 round-to-nearest: `u = 2^-24`. -/
noncomputable def u32 : ℝ := (2 : ℝ) ^ (-24 : ℤ)

/-- Higham's `γ_h = h·u / (1 - h·u)`. -/
noncomputable def gamma32 (h : ℕ) : ℝ := h * u32 / (1 - h * u32)

/-- binary32 RNE overflow threshold `2^128 - 2^103` (exact sums below it round to a finite value). -/
noncomputable def ovfThreshold32 : ℝ := 2 ^ 128 - 2 ^ 103

end FPLean.Lemmas
