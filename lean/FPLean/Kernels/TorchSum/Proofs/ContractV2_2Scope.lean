import FPLean.Kernels.TorchSum.Proofs.ContractV2_2

/-!
# Draft contract v2.2: the infinity clause is only a sufficient condition

v2.2's `InfSignPost` fixes the sign of an infinite result only when the finite inputs of the
opposite sign pass the no-overflow test with the frozen budget. That test is sufficient, not
necessary. On `o = +0`, `x = [+∞, -maxFinite, +0, +0]` (`-maxFinite = 0xFF7FFFFF`) no addition can
overflow downwards (argued, not proved here: the only negative finite input is `-maxFinite` itself,
and every other input is `+∞` or `+0`), yet `(1+u)^15 · maxFinite ≥ 2^128 - 2^103`, so the test fails and v2.2 does not
decide the sign:

* `v2_2_allows_negInf_negMax`: v2.2 accepts `-∞` on this input;
* `negMax_eval`: the model returns `+∞` there.

The input list is written inline in each statement, so the statements use only definitions from
the hashed statement files.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

attribute [local irreducible] ovfThreshold32

theorem toReal32_negMaxFinite :
    toReal32 0xFF7FFFFF#32 = -((2 ^ 24 - 1) * 2 ^ (104 : ℤ)) := by
  have h1 : sign32 0xFF7FFFFF#32 = true := by decide
  have h2 : exp32 0xFF7FFFFF#32 = 254 := by decide
  have h3 : frac32 0xFF7FFFFF#32 = 2 ^ 23 - 1 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

/-- **v2.2 accepts `-∞` on `[+∞, -maxFinite, +0, +0]`** (`o = +0`), although (argued, not proved) no
addition can overflow downwards: the v2.2 test on the opposite-sign part fails
(`(1+u)^15 · maxFinite ≥ 2^128 - 2^103`), v2.1's clause 6 fails on the same value, clause 7 fails on
`-maxFinite`, and clause 8 needs a `-∞` input. -/
theorem v2_2_allows_negInf_negMax :
    V2_2.SumPostV2_2 0#32 4 (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32]) V2.negInf32 := by
  have hx0 : ¬ IsFinite32 (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 0) := by decide
  have hacc : ∀ k, V2.AccuracyPost k 0#32 4
      (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32]) V2.negInf32 :=
    fun _ hadm => absurd (hadm.1.2 0 (by norm_num)) hx0
  have hnan : ∀ i < 4, ¬ IsNaN32 (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] i) :=
    fun i hi => by
      interval_cases i <;> (apply not_isNaN_of_decide; unfold V2.xsFun exp32 frac32; decide)
  have hneg : ∀ i < 4, V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] i ≠ V2.negInf32 :=
    fun i hi => by interval_cases i <;> decide
  have hnoNeg : ¬ V2.AnyInput 0#32 4 (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32])
      (· = V2.negInf32) := by
    rintro (h | ⟨i, hi, h⟩)
    · exact absurd h (by decide)
    · exact absurd h (hneg i hi)
  have hD : V2.refDepthD 4 = 15 := by decide
  -- the only infinity among the inputs is `+∞`
  have hinfPos : ∀ inf : BitVec 32, V2.AllInputs 0#32 4
      (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32]) (fun a => IsFinite32 a ∨ a = inf) →
      inf = V2.posInf32 := fun inf hall => by
    rcases hall.2 0 (by norm_num) with h | h
    · exact absurd h hx0
    · exact h.symm
  refine ⟨⟨hacc _, fun hadm => absurd (hadm.1.2 0 (by norm_num)) hx0, hacc _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_⟩
  · intro hz
    exact absurd (hz.2 0 (by norm_num)) (by unfold V2.xsFun IsZero32 exp32 frac32; decide)
  · rintro (h | ⟨i, hi, h⟩)
    · exact absurd h (not_isNaN_of_decide (by unfold exp32 frac32; decide))
    · exact absurd h (hnan i hi)
  · intro h; exact absurd h (not_isNaN_of_decide (by unfold V2.negInf32 exp32 frac32; decide))
  · intro _; decide
  · intro _ hq; exact absurd hq hnoNeg
  · intro inf _ _ hall hov
    exfalso
    have hinf := hinfPos inf hall
    subst hinf
    have hf0 : V2.finPart (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 0) = 0#32 := by
      decide
    have hf1 : V2.finPart (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 1) =
        0xFF7FFFFF#32 := by decide
    have hf2 : V2.finPart (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 2) = 0#32 := by
      decide
    have hf3 : V2.finPart (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 3) = 0#32 := by
      decide
    have hfo : V2.finPart 0#32 = 0#32 := by decide
    unfold V2.absSum at hov
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hfo, hD,
      toReal32_zero, toReal32_negMaxFinite, abs_zero, abs_neg, zero_add, add_zero, u32_eq,
      ovfThreshold32] at hov
    rw [abs_of_pos (by positivity)] at hov
    norm_num at hov
  · intro _ hall
    exfalso
    rcases hall.2 1 (by norm_num) with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · have : toReal32 (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 1) =
          -((2 ^ 24 - 1) * 2 ^ (104 : ℤ)) := toReal32_negMaxFinite
      rw [this] at h; norm_num at h
  · intro hq; exact absurd hq hnoNeg
  · intro inf _ _ hall hov
    exfalso
    have hinf := hinfPos inf hall
    subst hinf
    have hp0 : V2_2.oppFinPart V2.posInf32
        (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 0) = 0#32 := by decide
    have hp1 : V2_2.oppFinPart V2.posInf32
        (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 1) = 0xFF7FFFFF#32 := by decide
    have hp2 : V2_2.oppFinPart V2.posInf32
        (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 2) = 0#32 := by decide
    have hp3 : V2_2.oppFinPart V2.posInf32
        (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32] 3) = 0#32 := by decide
    have hpo : V2_2.oppFinPart V2.posInf32 0#32 = 0#32 := by decide
    unfold V2.absSum at hov
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp0, hp1, hp2, hp3, hpo, hD,
      toReal32_zero, toReal32_negMaxFinite, abs_zero, abs_neg, zero_add, add_zero, u32_eq,
      ovfThreshold32] at hov
    rw [abs_of_pos (by positivity)] at hov
    norm_num at hov

/-- **The model returns `+∞`** on `[+∞, -maxFinite, +0, +0]`. -/
theorem negMax_eval :
    torchSum .neonWheel 4 (V2.xsFun [V2.posInf32, 0xFF7FFFFF#32, 0#32, 0#32]) = V2.posInf32 := by
  decide +kernel


/-! ## The FPSR masks, as numbers (round 4)

The prose of the reports names the masks by value; these pin the values to the definitions
(the vendor's `fpsrIOC = 0x01`, `fpsrOFC = 0x04`, `fpsrUFC = 0x08`, `fpsrIXC = 0x10`). -/

theorem fpsrExcMask_v2_eq : V2.fpsrExcMask = 0x1D#32 := by
  unfold V2.fpsrExcMask; decide

theorem fpsrExcMask_v2_1_eq : V2_1.fpsrExcMask = 0x15#32 := by
  unfold V2_1.fpsrExcMask; decide

end FPLean.TorchSum
