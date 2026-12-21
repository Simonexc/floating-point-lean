import FPLean.Kernels.TorchSum.Proofs.Contract
import FPLean.Lemmas.SumTreeWitness

/-!
# Non-vacuity witnesses for the model-level contract

Input `wx` (`Lemmas/SumTreeWitness.lean`): `x₀ = 1.0f`, `xᵢ = 2^-24·(1 + 2^-23)` (`0x33800001`) for
`i ≥ 1`. Every addition `big + xᵢ` is a near-tie that rounds up, so errors accumulate.

* `n = 554`: `m = 17` cascade rows, so `multi_row_sum` runs one full block of `S = 16` rows (level 0),
  promotes it into level 1, and adds one leftover row; then one vector-tail step and a 2-element
  scalar tail. `depth = depthD = 33` (`depthBound = 66`). The model result is `1 + 290·2^-23`
  (`decide +kernel`, from the bits), the exact sum `1 + 553·(2^-24 + 2^-47)`. The error
  (`≈ 27·u`) exceeds the depth-26 budget `((1+u)^26 - 1)·Σ|xᵢ|`, so the bound genuinely needs a depth
  near `D(n)`; the contract (`D = 33`) holds on it.
* `n = 4` (smallest vector-path size): result `1 + 3·2^-23`, nonzero error.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

/-! ## Structure of `n = 554` -/

theorem w554_rows : 554 / 32 = 17 ∧ 2 ^ levelPower (554 / 32) = 16 ∧
    554 / 32 / 2 ^ levelPower (554 / 32) = 1 ∧ 554 / 32 % 2 ^ levelPower (554 / 32) = 1 := by
  decide

theorem w554_depth : (schedule .neonWheel 554).depth = 33 := by decide +kernel
theorem w554_depthD : depthD 554 = 33 := by decide
theorem w554_depthBound : depthBound 554 = 66 := by decide

/-! ## Values -/

theorem w554_eval : torchSum .neonWheel 554 wx = 0x3F800122#32 := by decide +kernel
theorem w4_eval : torchSum .neonWheel 4 wx = 0x3F800003#32 := by decide +kernel

theorem toReal32_r554 : toReal32 0x3F800122#32 = 1 + 290 * 2 ^ (-23 : ℤ) := by
  have h1 : sign32 0x3F800122#32 = false := by decide
  have h2 : exp32 0x3F800122#32 = 127 := by decide
  have h3 : frac32 0x3F800122#32 = 290 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem toReal32_r4 : toReal32 0x3F800003#32 = 1 + 3 * 2 ^ (-23 : ℤ) := by
  have h1 : sign32 0x3F800003#32 = false := by decide
  have h2 : exp32 0x3F800003#32 = 127 := by decide
  have h3 : frac32 0x3F800003#32 = 3 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem wx_succ (i : ℕ) : wx (i + 1) = 0x33800001#32 := rfl

theorem realSum_wx (n : ℕ) : realSum (n + 1) wx = 1 + n * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  unfold realSum
  rw [Finset.sum_range_succ']
  simp only [wx_succ, toReal32_wb, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show wx 0 = 0x3F800000#32 from rfl, toReal32_one]; ring

theorem absSum_wx (n : ℕ) : absSum (n + 1) wx = 1 + n * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  unfold absSum
  rw [Finset.sum_range_succ']
  simp only [wx_succ, toReal32_wb, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show wx 0 = 0x3F800000#32 from rfl, toReal32_one, abs_one, abs_of_pos (by positivity)]; ring

theorem wx_finite (n : ℕ) : ∀ i < n, IsFinite32 (wx i) := by
  intro i _
  cases i with
  | zero => decide
  | succ i => rw [wx_succ]; decide

theorem admissible_wx (n : ℕ) (hn : n ≤ 554) : AdmissibleFor 66 (n + 1) wx := by
  refine ⟨wx_finite _, ?_⟩
  rw [absSum_wx, u32_eq, ovfThreshold32]
  have : (n : ℝ) ≤ 554 := by exact_mod_cast hn
  have hb : ((1 : ℝ) + 2 ^ (-24 : ℤ)) ^ 66 ≤ 2 := by norm_num
  have hp : (0 : ℝ) ≤ (2 ^ 23 + 1) * 2 ^ (-47 : ℤ) := by positivity
  have hs : 1 + (n : ℝ) * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) ≤ 2 := by
    have : (554 : ℝ) * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) ≤ 1 := by norm_num
    nlinarith
  calc ((1 : ℝ) + 2 ^ (-24 : ℤ)) ^ 66 * (1 + n * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)))
      ≤ 2 * 2 := by
        apply mul_le_mul hb hs (by positivity) (by norm_num)
    _ < 2 ^ 128 - 2 ^ 103 := by norm_num

theorem admissibleFor_mono {h h' n : ℕ} {x : ℕ → BitVec 32} (hh : h ≤ h') (ha : AdmissibleFor h' n x) :
    AdmissibleFor h n x := by
  refine ⟨ha.1, lt_of_le_of_lt ?_ ha.2⟩
  apply mul_le_mul_of_nonneg_right (one_add_u32_pow_mono hh)
  unfold absSum; exact Finset.sum_nonneg fun i _ => abs_nonneg _

/-- **Non-vacuity, `n = 554`** (two cascade levels, leftover row, vector and scalar tails): the
input is admissible, the model contract applies, the result is finite and differs from the exact sum,
the error exceeds the depth-26 budget, and the contract's depth-`D(n) = 33` bound holds. -/
theorem modelContract_nonvacuous_554 :
    Admissible 554 wx ∧
    IsFinite32 (torchSum .neonWheel 554 wx) ∧
    toReal32 (torchSum .neonWheel 554 wx) ≠ realSum 554 wx ∧
    ((1 + u32) ^ 26 - 1) * absSum 554 wx < |toReal32 (torchSum .neonWheel 554 wx) - realSum 554 wx| ∧
    |toReal32 (torchSum .neonWheel 554 wx) - realSum 554 wx| ≤
      ((1 + u32) ^ depthD 554 - 1) * absSum 554 wx := by
  have hadm : Admissible 554 wx :=
    admissibleFor_mono (by rw [w554_depthD]; norm_num) (admissible_wx 553 (by norm_num))
  obtain ⟨hfin, hbound⟩ := torchSum_accuracy _ neonWheel_isNeonFamily 554 wx hadm
  refine ⟨hadm, hfin, ?_, ?_, hbound⟩
  · rw [w554_eval, toReal32_r554, show (554 : ℕ) = 553 + 1 from rfl, realSum_wx]; norm_num
  · rw [w554_eval, toReal32_r554, show (554 : ℕ) = 553 + 1 from rfl, realSum_wx, absSum_wx, u32_eq]
    norm_num [abs_of_pos]

/-- **Non-vacuity, `n = 4`** (vector path, no cascade rows): admissible, nonzero error, bound holds. -/
theorem modelContract_nonvacuous_4 :
    Admissible 4 wx ∧
    toReal32 (torchSum .neonWheel 4 wx) ≠ realSum 4 wx ∧
    |toReal32 (torchSum .neonWheel 4 wx) - realSum 4 wx| ≤
      ((1 + u32) ^ depthD 4 - 1) * absSum 4 wx := by
  have hadm : Admissible 4 wx :=
    admissibleFor_mono (by decide) (admissible_wx 3 (by norm_num))
  refine ⟨hadm, ?_, (torchSum_accuracy _ neonWheel_isNeonFamily 4 wx hadm).2⟩
  rw [w4_eval, toReal32_r4, show (4 : ℕ) = 3 + 1 from rfl, realSum_wx]; norm_num

end FPLean.TorchSum
