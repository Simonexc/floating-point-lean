import FPLean.Skeleton.ProofV2
import FPLean.Skeleton.AdequacyWitness

/-!
# Non-vacuity of the walking skeleton v2 (`SkeletonSumTrustedV2`)

* **Every `n`**: the all-`+0` array `List.replicate n 0#32` is v2-admissible
  (`zeros_admissible_v2`, proved symbolically, no evaluation at large `n`), and on it the v2 post
  forces the result to be exactly `0` (`zeros_post_exact`).
* **Large `n = 2^24 + 1`**: the all-zero array is v2-admissible but not v1-admissible
  (`v2_nonvacuous_large`); `skeleton_v2_zeros` instantiates the v2 contract at every `n`.
* **Small `n = 3`**: the v1 witness `wxs` (two inexact roundings) is v2-admissible, and every
  hypothesis of `subroutine_ok` holds at the concrete state `mkState sumCodeBytes wxs`
  (`Skeleton/ConcreteRun.lean`), so `skeleton_sum_trusted_v2` yields an actual finite
  `Arm64.Steps` run that returns with a power-form-accurate result (`skeleton_v2_nonvacuous_small`);
  the bound with exponent `n - 2` would be violated by that result (`skeleton_nonvacuous`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Skeleton

open Arm64 Arm64.Process FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

theorem isFinite32_zero : IsFinite32 0#32 := by decide

theorem toReal32_zero' : toReal32 0#32 = 0 := toReal32_zero_of 0#32 ⟨by decide, by decide⟩

theorem absSum_zeros (n : ℕ) : absSum (List.replicate n 0#32) = 0 := by
  simp [absSum, List.map_replicate, toReal32_zero']

theorem realSum_zeros (n : ℕ) : realSum (List.replicate n 0#32) = 0 := by
  simp [realSum, List.map_replicate, toReal32_zero']

/-- All-`+0` arrays are v2-admissible for every `n`. -/
theorem zeros_admissible_v2 (n : ℕ) : SumAdmissibleV2 (List.replicate n 0#32) := by
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [(List.eq_of_mem_replicate hb)]; exact isFinite32_zero
  · rw [absSum_zeros, mul_zero, ovfThreshold32]; norm_num

/-- On all-`+0` arrays the v2 post pins the real value of the result to `0`. -/
theorem zeros_post_exact (n : ℕ) (r : BitVec 32) (h : SumAccurateV2 (List.replicate n 0#32) r) :
    toReal32 r = 0 := by
  have h2 := h.2
  rw [absSum_zeros, realSum_zeros, mul_zero, sub_zero] at h2
  exact abs_nonpos_iff.1 h2

/-- The v2 contract at the all-zero array of any length (in particular `n ≥ 2^24 + 1`). -/
theorem skeleton_v2_zeros (n : ℕ) (entry : BitVec 64) (hE : EntryOk entry) :
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry
      (sumDslSpec (List.replicate n 0#32) (sumRealPostV2 (List.replicate n 0#32))) :=
  skeleton_sum_trusted_v2 _ entry (zeros_admissible_v2 n) hE

/-- **Large-`n` non-vacuity**: at `n = 2^24 + 1` the all-zero array is v2-admissible and not
v1-admissible (v1's domain is empty there: `v1_admissible_empty`). -/
theorem v2_nonvacuous_large :
    (List.replicate (2 ^ 24 + 1) 0#32).length = 2 ^ 24 + 1 ∧
    SumAdmissibleV2 (List.replicate (2 ^ 24 + 1) 0#32) ∧
    ¬ SumAdmissible (List.replicate (2 ^ 24 + 1) 0#32) :=
  ⟨List.length_replicate .., zeros_admissible_v2 _,
    v1_admissible_empty _ (by rw [List.length_replicate])⟩

/-- **Small-`n` non-vacuity of `SkeletonSumTrustedV2`** (`n = 3`): all hypotheses of
`subroutine_ok` hold at a concrete state, and there is an actual finite `Arm64.Steps` run from it
that returns with a v2-accurate result. -/
theorem skeleton_v2_nonvacuous_small :
    wxs.length = 3 ∧ SumAdmissibleV2 wxs ∧
    Specs.Dsl.AapcsEntry (mkState sumCodeBytes wxs) 0x1000#64 ∧
    Specs.Dsl.WellFormedEntry (mkState sumCodeBytes wxs) ∧
    CodeAt sumCodeBytes 0x1000#64 (mkState sumCodeBytes wxs).mem ∧
    Specs.Dsl.SepProp.Satisfies
      (Specs.Dsl.SepProp.sepConj (sumPre wxs 0x2000#64 (mkState sumCodeBytes wxs)) Specs.Dsl.emp)
      (mkState sumCodeBytes wxs).mem ∧
    ∃ sf : State, Steps Program.pureMem (mkState sumCodeBytes wxs) sf ∧
      Specs.Dsl.Returned (mkState sumCodeBytes wxs) sf ∧ sf.pc = 0x4001#64 ∧
      sumRealPostV2 wxs (mkState sumCodeBytes wxs) sf := by
  have hc : sumCodeBytes.length ≤ 4096 := by decide
  have hd : (floatBytes wxs).length ≤ 4096 := by decide
  have hadm := sumAdmissibleV2_of_v1 wxs_admissible
  have hreach := skeleton_sum_trusted_v2 wxs 0x1000#64 hadm entry_ok_1000 0x2000#64
    Specs.Dsl.emp _ (mkState_aapcs _ _) (mkState_wf _ _ hc hd) (mkMem_code _ _ hc)
    (mkState_pre _ _ hc hd)
  obtain ⟨sf, hsteps, hout⟩ := stepReaches_exists hreach
  obtain ⟨hret, hQ⟩ := outcome_returned hout
  exact ⟨rfl, hadm, mkState_aapcs _ _, mkState_wf _ _ hc hd, mkMem_code _ _ hc,
    mkState_pre _ _ hc hd, sf, hsteps, hret, hret.1, hQ⟩

end FPLean.Skeleton
