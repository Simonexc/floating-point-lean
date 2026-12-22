-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import FPLean.Lemmas.SumTree

/-!
# Proposed statements: T2 for binary32 summation trees (layer L2)

Definitions are in `Lemmas/SumTree.lean`; proofs (`<name>_holds`) in `Lemmas/SumTreeProofs.lean`.
`u = u32 = 2^-24`, `γ_h = gamma32 h = h·u/(1 - h·u)`, overflow threshold `ovfThreshold32 = 2^128 - 2^103`.

Gradual underflow is not assumed away: each addition is modelled by the bridge theorem
`fadd32_rel_error` (relative error `≤ u`, no absolute term), which holds through the subnormal range.
Overflow is excluded either by a hypothesis on the evaluated tree (`NoOverflow`: every addition node
has a finite result) or by the sufficient condition `(1+u)^h · sumAbs < 2^128 - 2^103`.

`depthNZ` (depth not counting additions of an operand that reads no input, e.g. the `+0.0f` start of
an accumulator) is `≤ depth`; all bounds are stated for every `h ≥ depthNZ t`, so they hold in
particular for `h = depth t`.
-/

namespace FPLean.Lemmas

open FPLean.Bridge SumTree

/-- **T2-tree.** Finite leaves, no overflow at any node: the result is finite and
`|ŝ - s| ≤ ((1+u)^h - 1) · ∑|xᵢ|` for every `h ≥ depthNZ t` (in particular `h = depth t`). -/
def SumTree_Error : Prop :=
  ∀ {α : Type} (x : α → BitVec 32) (t : SumTree α) (h : ℕ), t.depthNZ ≤ h →
    t.LeavesFinite x → t.NoOverflow x →
    IsFinite32 (t.eval x) ∧
      |toReal32 (t.eval x) - t.exact x| ≤ ((1 + u32) ^ h - 1) * t.sumAbs x

/-- **T2-tree, γ form.** As `SumTree_Error`, with `h·u < 1`: `|ŝ - s| ≤ γ_h · ∑|xᵢ|`. -/
def SumTree_ErrorGamma : Prop :=
  ∀ {α : Type} (x : α → BitVec 32) (t : SumTree α) (h : ℕ), t.depthNZ ≤ h → h * u32 < 1 →
    t.LeavesFinite x → t.NoOverflow x →
    |toReal32 (t.eval x) - t.exact x| ≤ gamma32 h * t.sumAbs x

/-- **No overflow, sufficient condition over ℝ.** Finite leaves and
`(1+u)^h · ∑|xᵢ| < 2^128 - 2^103` for some `h ≥ depthNZ t` imply that every node is finite. -/
def SumTree_NoOverflowSuff : Prop :=
  ∀ {α : Type} (x : α → BitVec 32) (t : SumTree α) (h : ℕ), t.depthNZ ≤ h →
    t.LeavesFinite x → (1 + u32) ^ h * t.sumAbs x < ovfThreshold32 → t.NoOverflow x

/-- **Higham, Lemma 3.1 (the step used).** `(1+u)^h - 1 ≤ h·u/(1 - h·u)` when `0 ≤ u`, `h·u < 1`. -/
def HighamGammaBound : Prop :=
  ∀ (u : ℝ) (h : ℕ), 0 ≤ u → h * u < 1 → (1 + u) ^ h - 1 ≤ h * u / (1 - h * u)

/-- **Coverage.** If the leaves are a permutation of `0, …, n-1` (each index exactly once), the
exact value and `sumAbs` are the plain sums over the inputs. -/
def SumTree_Coverage : Prop :=
  ∀ (n : ℕ) (x : ℕ → BitVec 32) (t : SumTree ℕ), t.leaves.Perm (List.range n) →
    t.exact x = ∑ i ∈ Finset.range n, toReal32 (x i) ∧
    t.sumAbs x = ∑ i ∈ Finset.range n, |toReal32 (x i)|

/-- **Sequential sum (1-accumulator loop), T2.** For `foldlSum32 xs = (((+0 + x₀) + x₁) + …)`
with all inputs finite and every partial sum finite, `|ŝ - s| ≤ γ_{n-1} · ∑|xᵢ|` where
`n = xs.length` (the first addition `+0 + x₀` is exact, hence `n - 1`, not `n`). -/
def Foldl_FAdd32_Error : Prop :=
  ∀ xs : List (BitVec 32), (∀ b ∈ xs, IsFinite32 b) →
    (∀ k ≤ xs.length, IsFinite32 (foldlSum32 (xs.take k))) →
    IsFinite32 (foldlSum32 xs) ∧
    |toReal32 (foldlSum32 xs) - (xs.map toReal32).sum| ≤
      ((1 + u32) ^ (xs.length - 1) - 1) * (xs.map fun b => |toReal32 b|).sum ∧
    ((xs.length - 1 : ℕ) * u32 < 1 →
      |toReal32 (foldlSum32 xs) - (xs.map toReal32).sum| ≤
        gamma32 (xs.length - 1) * (xs.map fun b => |toReal32 b|).sum)

/-- **Sequential sum, sufficient condition for no overflow.** Finite inputs and
`(1+u)^(n-1) · ∑|xᵢ| < 2^128 - 2^103` imply every partial sum is finite. -/
def Foldl_FAdd32_NoOverflowSuff : Prop :=
  ∀ xs : List (BitVec 32), (∀ b ∈ xs, IsFinite32 b) →
    (1 + u32) ^ (xs.length - 1) * (xs.map fun b => |toReal32 b|).sum < ovfThreshold32 →
    ∀ k ≤ xs.length, IsFinite32 (foldlSum32 (xs.take k))

end FPLean.Lemmas
