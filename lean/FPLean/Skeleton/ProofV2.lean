import FPLean.Skeleton.SpecTrustedV2
import FPLean.Skeleton.Adequacy

/-!
# Proofs for the walking skeleton v2 (`Skeleton/SpecTrustedV2.lean`)

* `subroutine_ok_sumDslSpec_mono`: rule of consequence for `Specs.Dsl.subroutine_ok` on the `sum`
  contract shape, proved directly from the trusted definitions (induction on `StepReaches`).
* `skeleton_sum_trusted_v2 : SkeletonSumTrustedV2`: T1 in trusted vocabulary (`sum_T1_trusted`)
  weakened by the power-form fold bound `foldl_fadd32_error_of_bound` (T2).
* `skeleton_v2_gamma_of_v2 : SkeletonSumTrustedV2 → SkeletonSumTrustedV2Gamma` (Higham 3.1) and
  `skeleton_v1_of_v2 : SkeletonSumTrustedV2 → SkeletonSumTrusted`: v2 is at least as strong as v1.
* `v1_admissible_empty`: v1's admissibility is unsatisfiable for `n ≥ 2^24 + 1`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Skeleton

open Arm64 FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- `StepReaches` is monotone in its target predicate. -/
theorem stepReaches_mono_v2 {P Q : State → Prop} (hPQ : ∀ s, P s → Q s) {s : State}
    (h : StepReaches Program.pureMem P s) : StepReaches Program.pureMem Q s := by
  induction h with
  | here hd => exact .here (hPQ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Rule of consequence for the `sum` contract shape in trusted vocabulary: weaken the pure
register post `Q` to `Q'`. -/
theorem subroutine_ok_sumDslSpec_mono (codeLoaded : Memory → Prop) (entry : BitVec 64)
    (xs : List (BitVec 32)) {Q Q' : State → State → Prop} (hQ : ∀ s0 sf, Q s0 sf → Q' s0 sf)
    (h : Specs.Dsl.subroutine_ok codeLoaded entry (sumDslSpec xs Q)) :
    Specs.Dsl.subroutine_ok codeLoaded entry (sumDslSpec xs Q') := by
  intro x R s0 hA hW hC hP
  refine stepReaches_mono_v2 ?_ (h x R s0 hA hW hC hP)
  intro sf hout
  rcases hout with ⟨hret, hcc, hm⟩ | hp | he | ho
  · refine Or.inl ⟨hret, hcc, ?_⟩
    obtain ⟨hh, ⟨h1, h2, hd, heq, ⟨h11, h12, hd1, heq1, ⟨hemp, hq⟩, hpts⟩, hr⟩, hmat⟩ := hm
    exact ⟨hh, ⟨h1, h2, hd, heq, ⟨h11, h12, hd1, heq1, ⟨hemp, hQ _ _ hq⟩, hpts⟩, hr⟩, hmat⟩
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr ho))

theorem absSum_nonneg (xs : List (BitVec 32)) : 0 ≤ absSum xs := by
  unfold absSum
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨b, _, rfl⟩; exact abs_nonneg _)

/-- v1 admissibility is v2 admissibility plus `(n-1)·u < 1`. -/
theorem sumAdmissible_iff_v2 (xs : List (BitVec 32)) :
    SumAdmissible xs ↔ SumAdmissibleV2 xs ∧ ((xs.length - 1 : ℕ) : ℝ) * u32 < 1 :=
  ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem sumAdmissibleV2_of_v1 {xs : List (BitVec 32)} (h : SumAdmissible xs) :
    SumAdmissibleV2 xs := ((sumAdmissible_iff_v2 xs).1 h).1

/-- T2, power form, for the T1 model under v2 admissibility. -/
theorem sumModel_accurate_v2 (xs : List (BitVec 32)) (h : SumAdmissibleV2 xs) :
    SumAccurateV2 xs (sumModel xs) := by
  obtain ⟨hfin, hbnd⟩ := h
  have e := foldl_fadd32_error_of_bound xs hfin hbnd
  rw [sumModel_eq_foldlSum32]
  unfold SumAccurateV2 realSum absSum
  exact ⟨e.1, e.2.1⟩

/-- Power form ⇒ γ form when `(n-1)·u < 1` (Higham, Lemma 3.1). -/
theorem sumAccurate_of_v2 {xs : List (BitVec 32)} {r : BitVec 32} (h : SumAccurateV2 xs r)
    (hu : ((xs.length - 1 : ℕ) : ℝ) * u32 < 1) : SumAccurate xs r := by
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (higham_gamma_bound u32 _ u32_nonneg hu) (absSum_nonneg xs)

theorem sumRealPost_of_v2 {xs : List (BitVec 32)} (hu : ((xs.length - 1 : ℕ) : ℝ) * u32 < 1)
    (s0 sf : State) (h : sumRealPostV2 xs s0 sf) : sumRealPost xs s0 sf := by
  obtain ⟨r, hv, hacc, hf⟩ := h
  exact ⟨r, hv, sumAccurate_of_v2 hacc hu, hf⟩

/-- **Walking skeleton v2 (power form)**, from T1 in trusted vocabulary (`sum_T1_trusted`) and the
power-form fold bound. -/
theorem skeleton_sum_trusted_v2 : SkeletonSumTrustedV2 := by
  intro xs entry hadm hE
  refine subroutine_ok_sumDslSpec_mono _ entry xs ?_ (sum_T1_trusted xs entry hE)
  rintro s0 sf ⟨hv, hf⟩
  exact ⟨sumModel xs, hv, sumModel_accurate_v2 xs hadm, hf⟩

/-- The γ corollary follows from v2. -/
theorem skeleton_v2_gamma_of_v2 (h : SkeletonSumTrustedV2) : SkeletonSumTrustedV2Gamma := by
  intro xs entry hadm hu hE
  exact subroutine_ok_sumDslSpec_mono _ entry xs (sumRealPost_of_v2 hu) (h xs entry hadm hE)

/-- **γ corollary, proved.** -/
theorem skeleton_sum_trusted_v2_gamma : SkeletonSumTrustedV2Gamma :=
  skeleton_v2_gamma_of_v2 skeleton_sum_trusted_v2

/-- **v2 implies v1**: wherever v1 is non-vacuous, v2 is at least as strong. -/
theorem skeleton_v1_of_v2 (h : SkeletonSumTrustedV2) : SkeletonSumTrusted := by
  intro xs entry hadm hE
  obtain ⟨hadm2, hu⟩ := (sumAdmissible_iff_v2 xs).1 hadm
  exact skeleton_v2_gamma_of_v2 h xs entry hadm2 hu hE

/-- v1 recovered through v2 (independent of the v1 proof `skeleton_sum_trusted`). -/
theorem skeleton_sum_trusted_via_v2 : SkeletonSumTrusted := skeleton_v1_of_v2 skeleton_sum_trusted_v2

/-- **v1's domain is empty for `n ≥ 2^24 + 1`** (review item S2). -/
theorem v1_admissible_empty (xs : List (BitVec 32)) (hn : 2 ^ 24 + 1 ≤ xs.length) :
    ¬ SumAdmissible xs := by
  rintro ⟨_, _, hu⟩
  have hk : ((2 : ℕ) ^ 24 : ℝ) ≤ ((xs.length - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ 24 ≤ xs.length - 1)
  have h1 : (2 : ℝ) ^ 24 * u32 = 1 := by rw [u32_eq]; norm_num
  have := mul_le_mul_of_nonneg_right hk u32_nonneg
  push_cast at this
  linarith

end FPLean.Skeleton
