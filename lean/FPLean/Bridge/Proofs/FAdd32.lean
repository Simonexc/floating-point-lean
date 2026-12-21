import FPLean.Bridge.Proofs.FAdd32Add
import FPLean.Bridge.Proofs.FAdd32Special
import FPLean.Lemmas.RoundRNE32Props

/-!
# Bridge theorems R1/R2 for binary32 `FADD` (`fpAdd fpFormat32 .RNE`, `FPCR = 0`)

* `fadd32_finite` (R1): finite operands and `|roundRNE32 (x+y)| < 2^128` ⇒ finite result whose
  value is `roundRNE32 (x+y)`.
* `fadd32_overflow` (R1-overflow): otherwise the result is the infinity with the sign of `x+y`
  and the flags are `OFC|IXC`.
* `fadd32_isFinite_iff`: for finite operands, finite result ⇔ `|roundRNE32 (x+y)| < 2^128`.
* `fadd32_rel_error` (R2): finite operands and finite result ⇒ `∃ δ, |δ| ≤ 2^-24 ∧
  result = (x+y)(1+δ)` (no absolute term: sums in the subnormal range are exact).
-/

set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Bridge

open AsmCore Arm64

theorem toReal32_zero_of (x : BitVec 32) (h : exp32 x = 0 ∧ frac32 x = 0) : toReal32 x = 0 := by
  unfold toReal32; simp [h.1, h.2]

/-- Composition: AlphaProof's `fpAdd` on finite binary32 operands meets the finite/overflow
contract for the exact real sum. -/
theorem fadd32_core (a b : BitVec 32) (ha : IsFinite32 a) (hb : IsFinite32 b) :
    (|roundRNE32 (toReal32 a + toReal32 b)| < 2 ^ 128 →
      IsFinite32 (fadd32 a b).1 ∧ toReal32 (fadd32 a b).1 = roundRNE32 (toReal32 a + toReal32 b)) ∧
    (2 ^ 128 ≤ |roundRNE32 (toReal32 a + toReal32 b)| →
      fadd32 a b = (BitVec.ofNat 32 (fpFormat32.packInf (decide (toReal32 a + toReal32 b < 0))),
        fpsrOFC ||| fpsrIXC)) := by
  unfold fadd32 fpAdd
  have hua := unpackFp32 a
  have hub := unpackFp32 b
  have haF := ha; have hbF := hb
  unfold IsFinite32 at ha hb
  simp only [ha, hb, ite_false] at hua hub
  have hn : processNaNs2 fpFormat32 a b = none := by
    unfold processNaNs2; rw [hua, hub]; split_ifs <;> simp
  rw [hn]
  simp only
  rw [hua, hub]
  by_cases za : exp32 a = 0 ∧ frac32 a = 0 <;> by_cases zb : exp32 b = 0 ∧ frac32 b = 0 <;>
    simp only [za, zb, ite_true, ite_false]
  · -- zero + zero
    rw [toReal32_zero_of a za, toReal32_zero_of b zb, add_zero, roundRNE32_zero]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by norm_num at h⟩
    · exact isFinite32_pack _ 0 0 (by norm_num) (by norm_num)
    · exact (toReal32_pack _ 0 0 (by norm_num) (by norm_num)).trans (by simp)
  · -- zero + finite
    rw [toReal32_zero_of a za, zero_add, roundRNE32_toReal32]
    have := abs_toReal32_lt b hbF
    exact ⟨fun _ => ⟨hbF, rfl⟩, fun h => absurd h (not_le.2 this)⟩
  · -- finite + zero
    rw [toReal32_zero_of b zb, add_zero, roundRNE32_toReal32]
    have := abs_toReal32_lt a haF
    exact ⟨fun _ => ⟨haF, rfl⟩, fun h => absurd h (not_le.2 this)⟩
  · -- finite + finite
    have key := addFiniteDyadic32_spec (sign32 a) (sig32 a) (e32 a) (sign32 b) (sig32 b) (e32 b)
      (sig32_pos a za) (sig32_pos b zb) (sig32_lt a) (sig32_lt b) (e32_ge a) (e32_ge b)
      (sig32_normal a) (sig32_normal b)
    rw [← toReal32_eq_dy, ← toReal32_eq_dy] at key
    obtain ⟨k1, k2⟩ := key
    refine ⟨fun h => k1 h, fun h => ?_⟩
    have := k2 h
    rw [this]; rfl

/-- **R1.** -/
theorem fadd32_finite (a b : BitVec 32) (ha : IsFinite32 a) (hb : IsFinite32 b)
    (h : |roundRNE32 (toReal32 a + toReal32 b)| < 2 ^ 128) :
    IsFinite32 (fadd32 a b).1 ∧ toReal32 (fadd32 a b).1 = roundRNE32 (toReal32 a + toReal32 b) :=
  (fadd32_core a b ha hb).1 h

/-- **R1-overflow.** -/
theorem fadd32_overflow (a b : BitVec 32) (ha : IsFinite32 a) (hb : IsFinite32 b)
    (h : 2 ^ 128 ≤ |roundRNE32 (toReal32 a + toReal32 b)|) :
    fadd32 a b = (if toReal32 a + toReal32 b < 0 then 0xFF800000#32 else 0x7F800000#32,
      fpsrOFC ||| fpsrIXC) := by
  rw [(fadd32_core a b ha hb).2 h]
  by_cases hs : toReal32 a + toReal32 b < 0 <;> simp only [hs, decide_true, decide_false, ite_true,
    ite_false] <;> rfl

theorem not_isFinite32_inf (s : Bool) :
    ¬ IsFinite32 (if s then 0xFF800000#32 else 0x7F800000#32) := by
  cases s <;> decide

/-- **R1-iff.** For finite operands the result is finite iff the rounded exact sum is below `2^128`. -/
theorem fadd32_isFinite_iff (a b : BitVec 32) (ha : IsFinite32 a) (hb : IsFinite32 b) :
    IsFinite32 (fadd32 a b).1 ↔ |roundRNE32 (toReal32 a + toReal32 b)| < 2 ^ 128 := by
  constructor
  · intro hf
    by_contra hc
    rw [fadd32_overflow a b ha hb (not_lt.1 hc)] at hf
    by_cases hs : toReal32 a + toReal32 b < 0
    · exact not_isFinite32_inf true (by simpa [hs] using hf)
    · exact not_isFinite32_inf false (by simpa [hs] using hf)
  · intro h; exact (fadd32_finite a b ha hb h).1

/-- Finite values are integer multiples of `2^-149`. -/
theorem toReal32_eq_int_mul (x : BitVec 32) :
    ∃ k : ℤ, toReal32 x = k * (2 : ℝ) ^ (-149 : ℤ) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e32 x = -149 + j := ⟨(e32 x + 149).toNat, by have := e32_ge x; omega⟩
  refine ⟨(if sign32 x then -1 else 1) * (sig32 x * 2 ^ j : ℕ), ?_⟩
  rw [toReal32_eq_dy, hj, zpow_add₀ (by norm_num), zpow_natCast]
  cases sign32 x <;> simp [sgn] <;> ring

/-- **R2.** Relative error with gradual underflow: no absolute error term. -/
theorem fadd32_rel_error (a b : BitVec 32) (ha : IsFinite32 a) (hb : IsFinite32 b)
    (hr : IsFinite32 (fadd32 a b).1) :
    ∃ δ : ℝ, |δ| ≤ (2 : ℝ) ^ (-24 : ℤ) ∧
      toReal32 (fadd32 a b).1 = (toReal32 a + toReal32 b) * (1 + δ) := by
  have h := (fadd32_isFinite_iff a b ha hb).1 hr
  rw [(fadd32_finite a b ha hb h).2]
  set s := toReal32 a + toReal32 b
  by_cases hs0 : s = 0
  · refine ⟨0, by simp, ?_⟩; rw [hs0, roundRNE32_zero]; ring
  by_cases hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |s|
  · refine ⟨(roundRNE32 s - s) / s, ?_, by field_simp; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 hs0)]
    exact abs_roundRNE32_sub_le_rel hn
  · -- subnormal range: the sum is representable, hence exact
    refine ⟨0, by simp, ?_⟩
    obtain ⟨ka, hka⟩ := toReal32_eq_int_mul a
    obtain ⟨kb, hkb⟩ := toReal32_eq_int_mul b
    have hsk : s = ((ka + kb : ℤ) : ℝ) * 2 ^ (-149 : ℤ) := by
      simp only [s, hka, hkb]; push_cast; ring
    have hk : |ka + kb| < 2 ^ 24 := by
      have h1 : |s| < 2 ^ (-126 : ℤ) := not_le.1 hn
      rw [hsk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-149 : ℤ))] at h1
      have h2 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [h2] at h1
      have h3 : |((ka + kb : ℤ) : ℝ)| < 2 ^ 23 :=
        lt_of_mul_lt_mul_right h1 (by positivity)
      have h4 : |ka + kb| < 2 ^ 23 := by
        rw [← Int.cast_abs] at h3; exact_mod_cast h3
      omega
    rw [roundRNE32_of_repr hsk hk le_rfl]; ring

/-! ## The proposed statements of `SpecFAdd32` hold -/

theorem roundRNE32_nearest_holds : RoundRNE32_Nearest :=
  fun r h => ⟨roundRNE32_mem_F32 r h, fun _ hz => roundRNE32_nearest r hz⟩

theorem roundRNE32_tieEven_holds : RoundRNE32_TieEven :=
  fun r h _ hz hne heq => roundRNE32_tieEven r h hz hne heq

theorem roundRNE32_threshold_holds : RoundRNE32_Threshold := roundRNE32_lt_iff

theorem fadd32_R1_holds : FAdd32_R1 :=
  fun a b ha hb h => fadd32_finite a b ha hb ((roundRNE32_lt_iff _).2 h)

theorem fadd32_overflow_holds : FAdd32_Overflow :=
  fun a b ha hb h => fadd32_overflow a b ha hb (not_lt.1 fun h' => absurd ((roundRNE32_lt_iff _).1 h') (not_lt.2 h))

theorem fadd32_finiteIff_holds : FAdd32_FiniteIff :=
  fun a b ha hb => (fadd32_isFinite_iff a b ha hb).trans (roundRNE32_lt_iff _)

theorem fadd32_relError_holds : FAdd32_RelError := fadd32_rel_error

theorem fadd32_special_holds : FAdd32_Special :=
  ⟨fadd32_snan_left, fadd32_snan_right, fadd32_qnan_left, fadd32_qnan_right, fadd32_inf_inf_same,
    fadd32_inf_inf_opp, fadd32_inf_left, fadd32_inf_right, fadd32_zero_zero, fadd32_zero_right,
    fadd32_zero_left⟩

/-! ## Non-vacuity witness

`1.0f + (2^-24 · (1 + 2^-23))`: finite operands, no overflow, and the exact sum `1 + 2^-24 + 2^-47`
is not representable; RNE rounds it up to `1 + 2^-23` (`0x3F800001`). So R1's hypotheses are
satisfiable with a genuinely inexact rounding. -/

theorem toReal32_one : toReal32 0x3F800000#32 = 1 := by
  have h1 : sign32 0x3F800000#32 = false := by decide
  have h2 : exp32 0x3F800000#32 = 127 := by decide
  have h3 : frac32 0x3F800000#32 = 0 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem toReal32_wb : toReal32 0x33800001#32 = (2 ^ 23 + 1) * 2 ^ (-47 : ℤ) := by
  have h1 : sign32 0x33800001#32 = false := by decide
  have h2 : exp32 0x33800001#32 = 103 := by decide
  have h3 : frac32 0x33800001#32 = 1 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem toReal32_wr : toReal32 0x3F800001#32 = 1 + 2 ^ (-23 : ℤ) := by
  have h1 : sign32 0x3F800001#32 = false := by decide
  have h2 : exp32 0x3F800001#32 = 127 := by decide
  have h3 : frac32 0x3F800001#32 = 1 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem fadd32_witness_bits : (fadd32 0x3F800000#32 0x33800001#32).1 = 0x3F800001#32 := by
  decide +kernel

theorem fadd32_nonvacuous :
    IsFinite32 0x3F800000#32 ∧ IsFinite32 0x33800001#32 ∧
    |toReal32 0x3F800000#32 + toReal32 0x33800001#32| < 2 ^ 128 - 2 ^ 103 ∧
    toReal32 (fadd32 0x3F800000#32 0x33800001#32).1 =
      roundRNE32 (toReal32 0x3F800000#32 + toReal32 0x33800001#32) ∧
    toReal32 (fadd32 0x3F800000#32 0x33800001#32).1 ≠
      toReal32 0x3F800000#32 + toReal32 0x33800001#32 := by
  have ha : IsFinite32 0x3F800000#32 := by decide
  have hb : IsFinite32 0x33800001#32 := by decide
  have hlt : |toReal32 0x3F800000#32 + toReal32 0x33800001#32| < 2 ^ 128 - 2 ^ 103 := by
    rw [toReal32_one, toReal32_wb, abs_of_pos (by positivity)]; norm_num
  refine ⟨ha, hb, hlt, (fadd32_R1_holds _ _ ha hb hlt).2, ?_⟩
  rw [fadd32_witness_bits, toReal32_wr, toReal32_one, toReal32_wb]
  norm_num

end FPLean.Bridge
