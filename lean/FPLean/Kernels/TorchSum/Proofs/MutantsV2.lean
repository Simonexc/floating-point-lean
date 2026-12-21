import FPLean.Kernels.TorchSum.Proofs.ContractV2_1
import FPLean.Kernels.TorchSum.Proofs.WitnessV2

/-!
# Mutant kills for contract v2 and draft v2.1

Each theorem says that the pointwise post rejects a wrong output on a concrete input (`n = 4`,
`o = +0` unless stated).

v2 (`V2.SumPost`):
* `v2_kills_negZero`: `-0` returned on `[+0, +0, +0, +0]` (signed-zero clause, `o = +0`).
* `v2_kills_sNaN`: the signalling NaN `0x7F800001` returned on `[0x7F800001, +0, +0, +0]` (the
  quiet-NaN clauses).
* `v2_kills_negInf`: `-∞` returned on `[+∞, +0, +0, +0]` (sign-of-`∞` clause; the finite parts are
  zero, so the no-overflow test holds).

v2.1 (`V2_1.SumPostV2_1`), kills v2 does not make:
* `v2_1_kills_negInf_maxFinite` and `v2_allows_negInf_maxFinite`: `-∞` returned on
  `[+∞, maxFinite, +0, +0]` is rejected by v2.1 and accepted by v2 (v2's no-overflow test on the finite
  parts fails at `maxFinite`). The model returns `+∞` there (`wMax_eval`).
* `v2_1_kills_negZero_negO` and `v2_allows_negZero_negO`: with `o = -0`, `-0` returned on
  `[-0, -0, -0, -0]` is rejected by v2.1 and accepted by v2. The model call returns `+0` there
  (`negZeros_negO_eval`).

The v2 kills are also v2.1 kills (`sumPost_of_V2_1`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

attribute [local irreducible] ovfThreshold32

/-! ## v2 -/

/-- `[+0, +0, +0, +0]`. -/
def wZeros : ℕ → BitVec 32 := V2.xsFun [0#32, 0#32, 0#32, 0#32]

/-- **(i)** v2 rejects `-0` on all-`+0` input with `o = +0`. -/
theorem v2_kills_negZero : ¬ V2.SumPost 0#32 4 wZeros 0x80000000#32 := by
  intro h
  have hz := h.2.2.2.1 ⟨isZero32_zero, fun i hi => by
    interval_cases i <;> (unfold wZeros V2.xsFun IsZero32 exp32 frac32; decide)⟩
  exact absurd (hz.2 sign32_zero) (by decide)

/-- `[sNaN 0x7F800001, +0, +0, +0]`. -/
def wSNaN : ℕ → BitVec 32 := V2.xsFun [0x7F800001#32, 0#32, 0#32, 0#32]

theorem not_isQNaN_sNaN : ¬ IsQNaN32 0x7F800001#32 := by
  unfold IsQNaN32 IsNaN32 exp32 frac32; decide

/-- **(ii)** v2 rejects the signalling NaN returned unchanged (some input is that sNaN). -/
theorem v2_kills_sNaN : ¬ V2.SumPost 0#32 4 wSNaN 0x7F800001#32 := by
  intro h
  exact not_isQNaN_sNaN (h.2.2.2.2.1 (Or.inr ⟨0, by norm_num, by
    unfold wSNaN V2.xsFun IsNaN32 exp32 frac32; decide⟩))

/-- **(iii)** v2 rejects `-∞` on `[+∞, +0, +0, +0]` with `o = +0`. -/
theorem v2_kills_negInf : ¬ V2.SumPost 0#32 4 wInf V2.negInf32 := by
  intro h
  obtain ⟨hinf, hany, hall, hov, -⟩ := infClause_nonvacuous
  have := h.2.2.2.2.2.2.2.2 V2.posInf32 hinf hany hall hov
  exact absurd this (by decide)

/-! ## v2.1: `[+∞, maxFinite, +0, +0]` -/

/-- `[+∞, maxFinite, +0, +0]`, `maxFinite = 0x7F7FFFFF = (2^24 - 1)·2^104`. -/
def wMax : ℕ → BitVec 32 := V2.xsFun [V2.posInf32, 0x7F7FFFFF#32, 0#32, 0#32]

theorem wMax_eval : torchSum .neonWheel 4 wMax = V2.posInf32 := by decide +kernel

theorem toReal32_maxFinite : toReal32 0x7F7FFFFF#32 = (2 ^ 24 - 1) * 2 ^ (104 : ℤ) := by
  have h1 : sign32 0x7F7FFFFF#32 = false := by decide
  have h2 : exp32 0x7F7FFFFF#32 = 254 := by decide
  have h3 : frac32 0x7F7FFFFF#32 = 2 ^ 23 - 1 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

/-- **v2.1 rejects `-∞` on `[+∞, maxFinite, +0, +0]`** (clause 7). -/
theorem v2_1_kills_negInf_maxFinite : ¬ V2_1.SumPostV2_1 0#32 4 wMax V2.negInf32 := by
  intro h
  have := h.2.2.2.2.2.2.2.2.2.1 (Or.inr ⟨0, by norm_num, rfl⟩)
    ⟨Or.inr ⟨GenericInf.isFinite32_zero, by rw [toReal32_zero]⟩, fun i hi => by
      interval_cases i
      · exact Or.inl rfl
      · refine Or.inr ⟨by decide, ?_⟩
        show 0 ≤ toReal32 0x7F7FFFFF#32
        rw [toReal32_maxFinite]; norm_num
      · exact Or.inr ⟨GenericInf.isFinite32_zero, by show 0 ≤ toReal32 0#32; rw [toReal32_zero]⟩
      · exact Or.inr ⟨GenericInf.isFinite32_zero, by show 0 ≤ toReal32 0#32; rw [toReal32_zero]⟩⟩
  exact absurd this (by decide)

theorem not_isNaN_of_decide {a : BitVec 32} (h : ¬ (exp32 a = 255 ∧ frac32 a ≠ 0)) : ¬ IsNaN32 a := h

/-- **v2 accepts `-∞` on `[+∞, maxFinite, +0, +0]`**: v2's sign-of-`∞` test fails on the finite
parts (`(1+u)^15 · maxFinite ≥ 2^128 - 2^103`), and no other clause decides the sign. -/
theorem v2_allows_negInf_maxFinite : V2.SumPost 0#32 4 wMax V2.negInf32 := by
  have hx0 : ¬ IsFinite32 (wMax 0) := by decide
  have hacc : ∀ k, V2.AccuracyPost k 0#32 4 wMax V2.negInf32 :=
    fun _ hadm => absurd (hadm.1.2 0 (by norm_num)) hx0
  have hnan : ∀ i < 4, ¬ IsNaN32 (wMax i) := fun i hi => by
    interval_cases i <;> (apply not_isNaN_of_decide; unfold wMax V2.xsFun exp32 frac32; decide)
  have hneg : ∀ i < 4, wMax i ≠ V2.negInf32 := fun i hi => by interval_cases i <;> decide
  refine ⟨hacc _, fun hadm => absurd (hadm.1.2 0 (by norm_num)) hx0, hacc _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    exact absurd (hz.2 0 (by norm_num)) (by unfold wMax V2.xsFun IsZero32 exp32 frac32; decide)
  · rintro (h | ⟨i, hi, h⟩)
    · exact absurd h (not_isNaN_of_decide (by unfold exp32 frac32; decide))
    · exact absurd h (hnan i hi)
  · intro h; exact absurd h (not_isNaN_of_decide (by unfold V2.negInf32 exp32 frac32; decide))
  · intro _; decide
  · intro _ hq
    rcases hq with h | ⟨i, hi, h⟩
    · exact absurd h (by decide)
    · exact absurd h (hneg i hi)
  · intro inf _ _ hall hov
    exfalso
    have hinf : inf = V2.posInf32 := by
      rcases hall.2 0 (by norm_num) with h | h
      · exact absurd h hx0
      · exact h.symm
    subst hinf
    have hf0 : V2.finPart (wMax 0) = 0#32 := by decide
    have hf1 : V2.finPart (wMax 1) = 0x7F7FFFFF#32 := by decide
    have hf2 : V2.finPart (wMax 2) = 0#32 := by decide
    have hf3 : V2.finPart (wMax 3) = 0#32 := by decide
    have hfo : V2.finPart 0#32 = 0#32 := by decide
    have hD : V2.refDepthD 4 = 15 := by decide
    unfold V2.absSum at hov
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hfo, hD,
      toReal32_zero, toReal32_maxFinite, abs_zero, zero_add, add_zero, u32_eq, ovfThreshold32] at hov
    rw [abs_of_pos (by positivity)] at hov
    norm_num at hov

/-! ## v2.1: all `-0` with `o = -0` -/

/-- `[-0, -0, -0, -0]`. -/
def wNegZeros : ℕ → BitVec 32 :=
  V2.xsFun [0x80000000#32, 0x80000000#32, 0x80000000#32, 0x80000000#32]

theorem negZeros_negO_eval : accSum .neonWheel 0x80000000#32 4 wNegZeros = 0#32 := by decide +kernel

theorem isZero32_negZero : IsZero32 0x80000000#32 := by unfold IsZero32 exp32 frac32; decide

theorem wNegZeros_isZero : ∀ i < 4, IsZero32 (wNegZeros i) := fun i hi => by
  interval_cases i <;> exact isZero32_negZero

theorem toReal32_negZero : toReal32 0x80000000#32 = 0 :=
  toReal32_zero_of _ ⟨by decide, by decide⟩

/-- **v2.1 rejects `-0` on all-`-0` input with `o = -0`.** -/
theorem v2_1_kills_negZero_negO : ¬ V2_1.SumPostV2_1 0x80000000#32 4 wNegZeros 0x80000000#32 := by
  intro h
  exact absurd (h.2.2.2.1 ⟨isZero32_negZero, wNegZeros_isZero⟩) (by decide)

/-- **v2 accepts it**: with `o = -0` v2 only requires a signed zero. -/
theorem v2_allows_negZero_negO : V2.SumPost 0x80000000#32 4 wNegZeros 0x80000000#32 := by
  have hr : ∀ i ∈ Finset.range 4, toReal32 (wNegZeros i) = 0 := fun i hi => by
    have := Finset.mem_range.mp hi
    interval_cases i <;> exact toReal32_negZero
  have hrs : V2.realSum 4 wNegZeros = 0 := Finset.sum_eq_zero hr
  have has : V2.absSum 4 wNegZeros = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hr i hi, abs_zero]
  have hfin : IsFinite32 0x80000000#32 := by decide
  have hacc : ∀ k, V2.AccuracyPost k 0x80000000#32 4 wNegZeros 0x80000000#32 := fun k _ =>
    ⟨hfin, by rw [hrs, has, toReal32_negZero]; simp⟩
  have hnf : ∀ i < 4, IsFinite32 (wNegZeros i) := fun i hi => by interval_cases i <;> decide
  have hnan : ¬ IsNaN32 0x80000000#32 := not_isNaN_of_isFinite hfin
  have hno : ∀ P : BitVec 32 → Prop, (∀ a, IsFinite32 a → ¬ P a) →
      ¬ V2.AnyInput 0x80000000#32 4 wNegZeros P := fun P hP => by
    rintro (h | ⟨i, hi, h⟩)
    · exact hP _ hfin h
    · exact hP _ (hnf i hi) h
  refine ⟨hacc _, fun _ _ => by rw [hrs, has, toReal32_negZero]; simp, hacc _,
    fun _ => ⟨isZero32_negZero, fun h => absurd h (by decide)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => absurd h (hno _ fun a ha hn => hn.1 |> fun e => ha e)
  · exact fun h => absurd h hnan
  · exact fun h => absurd h (hno _ fun a ha hn => hn ha)
  · exact fun h => absurd h (hno _ fun a ha he => by rw [he] at ha; exact absurd ha (by decide))
  · intro inf hinf h
    exact absurd h (hno _ fun a ha he => by rw [he] at ha; exact ha hinf.1)

end FPLean.TorchSum
