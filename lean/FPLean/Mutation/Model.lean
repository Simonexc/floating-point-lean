import FPLean.Skeleton.Proof

/-!
# Model mutants of the walking-skeleton spec (Phase 1, item 6)

Two mutations of the reference model `FPLean.Spikes.Sum.sumModel` (the T1 post of `sum_T1`):

* **M5** `sumModelRev xs = sumModel xs.reverse` (summation order reversed);
* **M6** `sumModelNegZero`: the same left fold started from `-0` (`0x80000000`) instead of `+0`.

For each: a concrete counterexample, kernel-checked (`decide +kernel`), and the resulting
`¬ ∀ xs, mutant xs = sumModel xs`. Since `sum_T1` pins `s0 = sumModel xs`, a T1 proof against the
mutated model fails on that input.

Both mutants are *invisible to the real-number skeleton post* (`SumAccurate`): reversal is another
valid sequential order with the same `γ_{n-1}` bound (`rev_accurate`, proved for all admissible
inputs), and `±0` have the same real value (`negZero_accurate_ce`). The bit-exact T1 statement is
what catches them.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Mutation

open AsmCore Arm64 FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas FPLean.Skeleton

/-- M5: reversed summation order. -/
def sumModelRev (xs : List (BitVec 32)) : BitVec 32 := sumModel xs.reverse

/-- M6: left fold started from `-0`. -/
def sumModelNegZero (xs : List (BitVec 32)) : BitVec 32 :=
  xs.foldl (fun s x => (fpAdd fpFormat32 .RNE s x).1) 0x80000000#32

/-- `[1.0, 2^-24, 2^-24]`: forward `(1 + 2^-24)` ties to even `1.0`, twice; reversed
`2^-24 + 2^-24 = 2^-23` exactly, then `1 + 2^-23` exactly. -/
def ceRev : List (BitVec 32) := [0x3F800000#32, 0x33800000#32, 0x33800000#32]

theorem ceRev_values : sumModel ceRev = 0x3F800000#32 ∧ sumModelRev ceRev = 0x3F800001#32 := by
  decide +kernel

theorem rev_wrong : ¬ ∀ xs, sumModelRev xs = sumModel xs := fun h => by
  have := h ceRev
  rw [ceRev_values.1, ceRev_values.2] at this
  exact absurd this (by decide)

/-- `[-0]`: `+0 + -0 = +0` but `-0 + -0 = -0`. -/
def ceNegZero : List (BitVec 32) := [0x80000000#32]

theorem ceNegZero_values :
    sumModel ceNegZero = 0x00000000#32 ∧ sumModelNegZero ceNegZero = 0x80000000#32 := by
  decide +kernel

theorem negZero_wrong : ¬ ∀ xs, sumModelNegZero xs = sumModel xs := fun h => by
  have := h ceNegZero
  rw [ceNegZero_values.1, ceNegZero_values.2] at this
  exact absurd this (by decide)

/-! ## The real-number post does not see these mutants -/

theorem realSum_reverse (xs : List (BitVec 32)) : realSum xs.reverse = realSum xs := by
  simp [realSum, List.map_reverse, List.sum_reverse]

theorem absSum_reverse (xs : List (BitVec 32)) : absSum xs.reverse = absSum xs := by
  simp [absSum, List.map_reverse, List.sum_reverse]

/-- M5 satisfies the skeleton's real-number post on every admissible input. -/
theorem rev_accurate (xs : List (BitVec 32)) (h : SumAdmissible xs) :
    SumAccurate xs (sumModelRev xs) := by
  obtain ⟨hf, hb, hu⟩ := h
  have hr : SumAdmissible xs.reverse :=
    ⟨fun b hb' => hf b (List.mem_reverse.mp hb'), by rwa [List.length_reverse, absSum_reverse],
      by rwa [List.length_reverse]⟩
  have := sumModel_accurate xs.reverse hr
  unfold SumAccurate at this ⊢
  rwa [realSum_reverse, absSum_reverse, List.length_reverse] at this

theorem toReal32_negZero : toReal32 0x80000000#32 = 0 := by
  have h2 : exp32 0x80000000#32 = 0 := by decide
  have h3 : frac32 0x80000000#32 = 0 := by decide
  unfold toReal32; rw [h2, h3]; simp

/-- M6 satisfies the skeleton's real-number post on its own counterexample. -/
theorem negZero_accurate_ce : SumAdmissible ceNegZero ∧ SumAccurate ceNegZero (sumModelNegZero ceNegZero) := by
  have hr : realSum ceNegZero = 0 := by simp [realSum, ceNegZero, toReal32_negZero]
  have ha : absSum ceNegZero = 0 := by simp [absSum, ceNegZero, toReal32_negZero]
  refine ⟨⟨by simp [ceNegZero]; decide, ?_, ?_⟩, ?_, ?_⟩
  · rw [ha, ovfThreshold32]; norm_num
  · simp [ceNegZero]
  · rw [ceNegZero_values.2]; decide
  · rw [ceNegZero_values.2, hr, ha, toReal32_negZero]; simp

end FPLean.Mutation
