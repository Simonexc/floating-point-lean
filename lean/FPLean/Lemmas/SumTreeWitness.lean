-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Lemmas.SumTreeProofs

/-!
# Non-vacuity witnesses for T2-tree and the sequential-sum corollary

Inputs `x₀ = 1.0f` (`0x3F800000`), `x₁ = x₂ = 2^-24 · (1 + 2^-23)` (`0x33800001`), tree
`(x₀ + x₁) + x₂` (depth 2; it is also `foldlSum32 [x₀, x₁, x₂]` up to the exact `+0` start).

* `x₀ + x₁ = 1 + 2^-24 + 2^-47` rounds up to `1 + 2^-23` (`0x3F800001`);
* `(1 + 2^-23) + x₂` rounds up to `1 + 2^-22` (`0x3F800002`).

Exact sum `s = 1 + 2^-23 + 2^-46`; error `2^-23 - 2^-46 > 0`. The depth-1 bound
`((1+u) - 1) · ∑|xᵢ| ≈ 2^-24` is violated, so the depth-2 factor is genuinely needed; the depth-2
bound `((1+u)^2 - 1) · ∑|xᵢ| ≈ 2^-23 + 2^-46` holds (nearly tight).
-/

set_option maxRecDepth 10000

namespace FPLean.Lemmas

open FPLean.Bridge SumTree

/-- Witness inputs. -/
def wx : ℕ → BitVec 32
  | 0 => 0x3F800000#32
  | _ => 0x33800001#32

/-- Witness tree `(x₀ + x₁) + x₂`. -/
def wt : SumTree ℕ := .add (.add (.leaf 0) (.leaf 1)) (.leaf 2)

theorem wt_eval_inner : (fadd32 (wx 0) (wx 1)).1 = 0x3F800001#32 := by decide +kernel

theorem wt_eval : wt.eval wx = 0x3F800002#32 := by decide +kernel

theorem toReal32_w2 : toReal32 0x3F800002#32 = 1 + 2 ^ (-22 : ℤ) := by
  have h1 : sign32 0x3F800002#32 = false := by decide
  have h2 : exp32 0x3F800002#32 = 127 := by decide
  have h3 : frac32 0x3F800002#32 = 2 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem wt_leaves : wt.leaves = [0, 1, 2] := rfl

theorem wt_exact : wt.exact wx = 1 + 2 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  simp only [exact, wt_leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  show toReal32 0x3F800000#32 + (toReal32 0x33800001#32 + (toReal32 0x33800001#32 + 0)) = _
  rw [toReal32_one, toReal32_wb]; ring

theorem wt_sumAbs : wt.sumAbs wx = 1 + 2 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  simp only [sumAbs, wt_leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  show |toReal32 0x3F800000#32| + (|toReal32 0x33800001#32| + (|toReal32 0x33800001#32| + 0)) = _
  rw [toReal32_one, toReal32_wb, abs_one, abs_of_pos (by positivity)]; ring

theorem wt_leavesFinite : wt.LeavesFinite wx := by
  intro i hi
  simp only [wt_leaves, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> decide

/-- Non-vacuity of `SumTree_Error` / `SumTree_NoOverflowSuff` / `SumTree_Coverage`: the
hypotheses hold on a depth-2 tree with two inexact roundings, the result differs from the exact
sum, the bound with `h = 1` is violated, and the bound with `h = depth = 2` holds. -/
theorem sumTree_nonvacuous :
    wt.depth = 2 ∧ wt.depthNZ = 2 ∧ wt.leaves.Perm (List.range 3) ∧
    wt.LeavesFinite wx ∧
    (1 + u32) ^ wt.depth * wt.sumAbs wx < ovfThreshold32 ∧
    wt.NoOverflow wx ∧
    toReal32 (wt.eval wx) ≠ wt.exact wx ∧
    ((1 + u32) ^ 1 - 1) * wt.sumAbs wx < |toReal32 (wt.eval wx) - wt.exact wx| ∧
    |toReal32 (wt.eval wx) - wt.exact wx| ≤ ((1 + u32) ^ wt.depth - 1) * wt.sumAbs wx ∧
    |toReal32 (wt.eval wx) - wt.exact wx| ≤ gamma32 wt.depth * wt.sumAbs wx := by
  have hd : wt.depth = 2 := rfl
  have hsuff : (1 + u32) ^ wt.depth * wt.sumAbs wx < ovfThreshold32 := by
    rw [hd, wt_sumAbs, u32_eq, ovfThreshold32]; norm_num
  have ho : wt.NoOverflow wx :=
    sumTree_noOverflowSuff_holds wx wt _ (depthNZ_le_depth wt) wt_leavesFinite hsuff
  have herr := sumTree_error_holds wx wt _ (depthNZ_le_depth wt) wt_leavesFinite ho
  have hgam := sumTree_errorGamma_holds wx wt _ (depthNZ_le_depth wt)
    (by rw [hd, u32_eq]; norm_num) wt_leavesFinite ho
  refine ⟨hd, rfl, by rw [wt_leaves]; decide, wt_leavesFinite, hsuff, ho, ?_, ?_, herr.2, hgam⟩
  · rw [wt_eval, toReal32_w2, wt_exact]; norm_num
  · rw [wt_eval, toReal32_w2, wt_exact, wt_sumAbs, u32_eq]; norm_num [abs_of_pos]

/-- Witness list for the sequential sum. -/
def wxs : List (BitVec 32) := [0x3F800000#32, 0x33800001#32, 0x33800001#32]

theorem wxs_eval : foldlSum32 wxs = 0x3F800002#32 := by decide +kernel

theorem wxs_take1 : foldlSum32 (wxs.take 1) = 0x3F800000#32 := by decide +kernel

theorem wxs_take2 : foldlSum32 (wxs.take 2) = 0x3F800001#32 := by decide +kernel

/-- Non-vacuity of `foldl_fadd32_error` (`n = 3`, more than one iteration, two inexact roundings):
the hypotheses hold, the error is nonzero, the bound with exponent `n - 2` is violated and the
bound with exponent `n - 1 = 2` holds. -/
theorem foldl_fadd32_nonvacuous :
    wxs.length = 3 ∧ (∀ b ∈ wxs, IsFinite32 b) ∧
    (∀ k ≤ wxs.length, IsFinite32 (foldlSum32 (wxs.take k))) ∧
    toReal32 (foldlSum32 wxs) ≠ (wxs.map toReal32).sum ∧
    ((1 + u32) ^ (wxs.length - 2) - 1) * (wxs.map fun b => |toReal32 b|).sum <
      |toReal32 (foldlSum32 wxs) - (wxs.map toReal32).sum| ∧
    |toReal32 (foldlSum32 wxs) - (wxs.map toReal32).sum| ≤
      gamma32 (wxs.length - 1) * (wxs.map fun b => |toReal32 b|).sum := by
  have hx : ∀ b ∈ wxs, IsFinite32 b := by
    intro b hb
    simp only [wxs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  have hp : ∀ k ≤ wxs.length, IsFinite32 (foldlSum32 (wxs.take k)) := by
    intro k hk
    have hk' : k ≤ 3 := hk
    interval_cases k
    · decide
    · rw [wxs_take1]; decide
    · rw [wxs_take2]; decide
    · rw [List.take_of_length_le (by decide), wxs_eval]; decide
  have hs : (wxs.map toReal32).sum = 1 + 2 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
    simp only [wxs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [toReal32_one, toReal32_wb]; ring
  have ha : (wxs.map fun b => |toReal32 b|).sum = 1 + 2 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
    simp only [wxs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [toReal32_one, toReal32_wb, abs_one, abs_of_pos (by positivity)]; ring
  have hn : wxs.length = 3 := rfl
  refine ⟨hn, hx, hp, ?_, ?_, (foldl_fadd32_error wxs hx hp).2.2 (by rw [hn, u32_eq]; norm_num)⟩
  · rw [wxs_eval, toReal32_w2, hs]; norm_num
  · rw [wxs_eval, toReal32_w2, hs, ha, hn, u32_eq]; norm_num [abs_of_pos]

end FPLean.Lemmas
