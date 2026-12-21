import FPLean.Kernels.TorchSum.Proofs.BinaryV2
import FPLean.Kernels.TorchSum.Proofs.Witness

/-!
# Non-vacuity witnesses for contract v2

* `infClause_nonvacuous`: Astra's `[+∞, +0, +0, +0]` (S3) satisfies every premise of the `∞`-sign
  clause of `V2.SpecialPost`, and the model returns `+∞` (v1 allowed `-∞`).
* `negZeros_eval`: `[-0, -0, -0, -0]` gives `+0` (v1 did not determine the sign).
* `sNaN_eval`: a signalling NaN input gives its quieted payload (`0x7F800001 ↦ 0x7FC00001`): a
  quiet NaN, as clause 2 requires (the payload itself is T1-only).
* `accuracyV2_nonvacuous_554`: v1's `n = 554` witness is admissible for v2 and has nonzero error, so
  the v2 accuracy clause is not vacuous.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

/-- `[+∞, +0, +0, +0]`. -/
def wInf : ℕ → BitVec 32 := V2.xsFun [V2.posInf32, 0#32, 0#32, 0#32]

theorem wInf_eval : torchSum .neonWheel 4 wInf = V2.posInf32 := by decide +kernel

theorem infClause_nonvacuous :
    IsInf32 V2.posInf32 ∧ V2.AnyInput 0#32 4 wInf (· = V2.posInf32) ∧
    V2.AllInputs 0#32 4 wInf (fun a => IsFinite32 a ∨ a = V2.posInf32) ∧
    (1 + u32) ^ V2.refDepthD 4 * (|toReal32 (V2.finPart 0#32)| + V2.absSum 4 (fun i => V2.finPart (wInf i))) <
      ovfThreshold32 ∧
    torchSum .neonWheel 4 wInf = V2.posInf32 := by
  have hfp : ∀ i ∈ Finset.range 4, |toReal32 (V2.finPart (wInf i))| = 0 := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    have : V2.finPart (wInf i) = 0#32 := by interval_cases i <;> decide
    rw [this, toReal32_zero, abs_zero]
  refine ⟨by unfold IsInf32 exp32 frac32 V2.posInf32; decide, Or.inr ⟨0, by decide, rfl⟩,
    ⟨Or.inl GenericInf.isFinite32_zero, fun i hi => by interval_cases i <;> decide⟩, ?_, wInf_eval⟩
  have h0 : V2.finPart 0#32 = 0#32 := by decide
  rw [V2.absSum, Finset.sum_eq_zero hfp, h0, toReal32_zero, abs_zero, add_zero, mul_zero]
  unfold ovfThreshold32; norm_num

/-- `[-0, -0, -0, -0]` gives `+0`. -/
theorem negZeros_eval :
    torchSum .neonWheel 4 (V2.xsFun [0x80000000#32, 0x80000000#32, 0x80000000#32, 0x80000000#32]) =
      0#32 := by decide +kernel

/-- `[sNaN 0x7F800001, +0, +0, +0]` gives the quiet NaN `0x7FC00001`. -/
theorem sNaN_eval :
    torchSum .neonWheel 4 (V2.xsFun [0x7F800001#32, 0#32, 0#32, 0#32]) = 0x7FC00001#32 := by
  decide +kernel

/-- **Non-vacuity of the v2 accuracy clause** (`n = 554`, `o = +0`): admissible, nonzero error,
within the frozen budget. -/
theorem accuracyV2_nonvacuous_554 :
    V2.AdmissibleFor (V2.refDepthD 554) 0#32 554 wx ∧
    toReal32 (torchSum .neonWheel 554 wx) ≠ toReal32 0#32 + V2.realSum 554 wx ∧
    |toReal32 (torchSum .neonWheel 554 wx) - (toReal32 0#32 + V2.realSum 554 wx)| ≤
      ((1 + u32) ^ V2.refDepthD 554 - 1) * (|toReal32 0#32| + V2.absSum 554 wx) := by
  obtain ⟨hadm, -, hne, -, -⟩ := modelContract_nonvacuous_554
  have hadm' : V2.AdmissibleFor (V2.refDepthD 554) 0#32 554 wx :=
    ⟨⟨GenericInf.isFinite32_zero, hadm.1⟩, by
      rw [toReal32_zero, abs_zero, zero_add]; exact hadm.2⟩
  refine ⟨hadm', by rw [toReal32_zero, zero_add]; exact hne, ?_⟩
  exact ((torchSumContractV2_neonWheel.2 554 wx).1 hadm').2

end FPLean.TorchSum
