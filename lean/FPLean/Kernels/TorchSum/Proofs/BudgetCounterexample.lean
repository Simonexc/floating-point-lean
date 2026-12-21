import FPLean.Kernels.TorchSum.Proofs.WitnessV2

/-!
# The depth-3 budget is too small at `n = 4` (review counterexample S10)

Input `x = [1, b, b, b]`, initial accumulator `o = b`, `b = 0x33800001` (`2^-24·(1 + 2^-23)`).
The model call (`accSum .neonWheel`, the binary's `*out + inner`) returns `0x3F800004`
(`1 + 4·2^-23`), from the bits (`s10_eval`). The exact sum is `1 + 4b = 1 + 2^-22 + 2^-45`, so the
error is `2^-22 - 2^-45 ≈ 3.99999952·u` (`u = 2^-24`), above the depth-3 allowance
`((1+u)^3 - 1)·(|o| + Σ|xᵢ|) ≈ 3.00000089·u`.

* `s10_not_depth3`: the input is admissible for depth 3 and the model result violates
  `AccuracyPost 3`: a frozen budget of 3 at `n = 4` would be false of the model.
* `s10_depth4`: the depth-4 bound holds at this input (the counterexample is tight).
* `s10_frozen_budget`: the frozen budget is `refDepthD 4 = 15`, and the v2 accuracy clause holds
  there (an instance of `accSum_sumPost`, which is proved for every input).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

attribute [local irreducible] ovfThreshold32

/-- `b = 0x33800001`. -/
def s10b : BitVec 32 := 0x33800001#32

/-- `x = [1, b, b, b]`. -/
def s10x : ℕ → BitVec 32 := V2.xsFun [0x3F800000#32, s10b, s10b, s10b]

/-- The model's result at the S10 input (`o = b`, `n = 4`). -/
theorem s10_eval : accSum .neonWheel s10b 4 s10x = 0x3F800004#32 := by decide +kernel

theorem toReal32_s10r : toReal32 0x3F800004#32 = 1 + 4 * 2 ^ (-23 : ℤ) := by
  have h1 : sign32 0x3F800004#32 = false := by decide
  have h2 : exp32 0x3F800004#32 = 127 := by decide
  have h3 : frac32 0x3F800004#32 = 4 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem s10_sums : V2.realSum 4 s10x = 1 + 3 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) ∧
    V2.absSum 4 s10x = 1 + 3 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  have h0 : s10x 0 = 0x3F800000#32 := rfl
  have h1 : s10x 1 = 0x33800001#32 := rfl
  have h2 : s10x 2 = 0x33800001#32 := rfl
  have h3 : s10x 3 = 0x33800001#32 := rfl
  unfold V2.realSum V2.absSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, toReal32_one, toReal32_wb]
  constructor
  · ring
  · rw [abs_one, abs_of_pos (by positivity)]; ring

theorem s10_admissible (h : ℕ) (hh : h ≤ 15) : V2.AdmissibleFor h s10b 4 s10x := by
  refine ⟨⟨by unfold s10b; decide, fun i hi => by interval_cases i <;> decide⟩, ?_⟩
  rw [s10_sums.2, show s10b = 0x33800001#32 from rfl, toReal32_wb, u32_eq, ovfThreshold32]
  have hb : ((1 : ℝ) + 2 ^ (-24 : ℤ)) ^ h ≤ 2 := by
    calc ((1 : ℝ) + 2 ^ (-24 : ℤ)) ^ h ≤ (1 + 2 ^ (-24 : ℤ)) ^ 15 :=
          pow_le_pow_right₀ (by norm_num) hh
      _ ≤ 2 := by norm_num
  have hs : |((2 : ℝ) ^ 23 + 1) * 2 ^ (-47 : ℤ)| + (1 + 3 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ))) ≤ 2 := by
    rw [abs_of_pos (by positivity)]; norm_num
  calc ((1 : ℝ) + 2 ^ (-24 : ℤ)) ^ h *
        (|((2 : ℝ) ^ 23 + 1) * 2 ^ (-47 : ℤ)| + (1 + 3 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ))))
      ≤ 2 * 2 := mul_le_mul hb hs (by positivity) (by norm_num)
    _ < 2 ^ 128 - 2 ^ 103 := by norm_num

/-- **S10: the depth-3 power-form bound is false of the model** at `x = [1, b, b, b]`, `o = b`,
`b = 0x33800001` (`n = 4`): the input is admissible and the model result violates the bound. -/
theorem s10_not_depth3 : ¬ V2.AccuracyPost 3 s10b 4 s10x (accSum .neonWheel s10b 4 s10x) := by
  intro h
  have := (h (s10_admissible 3 (by norm_num))).2
  rw [s10_eval, toReal32_s10r, s10_sums.1, s10_sums.2, show s10b = 0x33800001#32 from rfl,
    toReal32_wb, u32_eq] at this
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 ^ 23 + 1) * 2 ^ (-47 : ℤ))] at this
  norm_num [abs_of_pos] at this

/-- The depth-4 power-form bound holds at the S10 input. -/
theorem s10_depth4 : V2.AccuracyPost 4 s10b 4 s10x (accSum .neonWheel s10b 4 s10x) := by
  intro _
  refine ⟨by rw [s10_eval]; decide, ?_⟩
  rw [s10_eval, toReal32_s10r, s10_sums.1, s10_sums.2, show s10b = 0x33800001#32 from rfl,
    toReal32_wb, u32_eq]
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 ^ 23 + 1) * 2 ^ (-47 : ℤ))]
  norm_num [abs_of_pos]

/-- The frozen budget at `n = 4` is `15`, and the v2 accuracy clause holds at the S10 input. -/
theorem s10_frozen_budget :
    V2.refDepthD 4 = 15 ∧
      V2.AccuracyPost (V2.refDepthD 4) s10b 4 s10x (accSum .neonWheel s10b 4 s10x) :=
  ⟨by decide, (accSum_sumPost .neonWheel neonWheel_isNeonFamily (by norm_num) s10b s10x).1⟩

end FPLean.TorchSum
