import FPLean.Bridge.SpecFAdd32
import Mathlib.Tactic

/-!
# Lemmas on `roundEven`, `ulpExp32`, `roundRNE32`

General real-number facts about the spec rounding of `FPLean.Bridge.SpecFAdd32`.
-/

namespace FPLean.Bridge

/-- If `x` is within `1/2` of the integer `n` (strictly), `roundEven x = n`. -/
theorem roundEven_eq_of_abs_lt {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) : roundEven x = n := by
  rw [abs_lt] at h
  unfold roundEven
  by_cases hx : (n : ℝ) ≤ x
  · have hf : ⌊x⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hf]; simp only [show x - (n : ℝ) < 1 / 2 by linarith, ite_true]
  · have hf : ⌊x⌋ = n - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf]; push_cast
    simp only [show ¬ (x - ((n : ℝ) - 1) < 1 / 2) by linarith,
      show 1 / 2 < x - ((n : ℝ) - 1) by linarith, ite_true, ite_false]
    ring

/-- On an exact tie `x = n + 1/2`, `roundEven` picks the even neighbour. -/
theorem roundEven_tie (n : ℤ) : roundEven ((n : ℝ) + 1 / 2) = if Even n then n else n + 1 := by
  have hf : ⌊(n : ℝ) + 1 / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
  unfold roundEven
  rw [hf]
  simp

theorem roundEven_intCast (n : ℤ) : roundEven (n : ℝ) = n :=
  roundEven_eq_of_abs_lt (by simp)

/-- `roundEven` is within `1/2`. -/
theorem abs_roundEven_sub_le (x : ℝ) : |(roundEven x : ℝ) - x| ≤ 1 / 2 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  unfold roundEven
  split_ifs with ha hb hc
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith

theorem roundEven_neg (x : ℝ) : roundEven (-x) = -roundEven x := by
  by_cases hi : |x - ⌊x⌋ - 1 / 2| = 0
  · -- tie
    have hx : x = (⌊x⌋ : ℝ) + 1 / 2 := by rw [abs_eq_zero] at hi; linarith
    generalize ⌊x⌋ = n at hx
    subst hx
    have hnx : -((n : ℝ) + 1 / 2) = ((-n - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    rw [hnx, roundEven_tie, roundEven_tie]
    by_cases he : Even n
    · have : ¬ Even (-n - 1) := by
        rw [Int.not_even_iff_odd]; exact (he.neg).sub_odd odd_one
      simp only [this, he, ite_true, ite_false]; ring
    · have : Even (-n - 1) := by
        rw [Int.not_even_iff_odd] at he; exact (he.neg).sub_odd odd_one
      simp only [this, he, ite_true, ite_false]; ring
  · have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    rcases lt_or_gt_of_ne (show x - ⌊x⌋ - 1 / 2 ≠ 0 by intro h0; rw [h0] at hi; simp at hi) with hl | hl
    · have e1 : roundEven x = ⌊x⌋ := roundEven_eq_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
      have e2 : roundEven (-x) = -⌊x⌋ := roundEven_eq_of_abs_lt (by
        push_cast; rw [abs_lt]; constructor <;> linarith)
      rw [e1, e2]
    · have e1 : roundEven x = ⌊x⌋ + 1 := roundEven_eq_of_abs_lt (by
        push_cast; rw [abs_lt]; constructor <;> linarith)
      have e2 : roundEven (-x) = -(⌊x⌋ + 1) := roundEven_eq_of_abs_lt (by
        push_cast; rw [abs_lt]; constructor <;> linarith)
      rw [e1, e2]

theorem roundEven_le_of_lt {x : ℝ} {m : ℤ} (h : x < m) : roundEven x ≤ m := by
  have := abs_roundEven_sub_le x
  rw [abs_le] at this
  have : (roundEven x : ℝ) < m + 1 := by linarith
  have : roundEven x < m + 1 := by exact_mod_cast this
  omega

theorem le_roundEven_of_le {x : ℝ} {m : ℤ} (h : (m : ℝ) ≤ x) : m ≤ roundEven x := by
  have := abs_roundEven_sub_le x
  rw [abs_le] at this
  have : (m : ℝ) - 1 < roundEven x := by linarith
  have : m - 1 < roundEven x := by exact_mod_cast this
  omega

/-- `Int.log 2` pinned by a dyadic bracket. -/
theorem int_log_two_eq {t : ℝ} {k : ℤ} (h1 : (2 : ℝ) ^ k ≤ t) (h2 : t < (2 : ℝ) ^ (k + 1)) :
    Int.log 2 t = k := by
  have ht : 0 < t := lt_of_lt_of_le (zpow_pos (by norm_num) k) h1
  have a := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) ht).1 (by exact_mod_cast h1)
  have b := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) ht).1 (by exact_mod_cast h2)
  omega

theorem ulpExp32_neg (r : ℝ) : ulpExp32 (-r) = ulpExp32 r := by simp [ulpExp32]

theorem roundRNE32_neg (r : ℝ) : roundRNE32 (-r) = -roundRNE32 r := by
  unfold roundRNE32
  rw [ulpExp32_neg, neg_div, roundEven_neg]
  push_cast; ring

theorem roundRNE32_zero : roundRNE32 0 = 0 := by
  unfold roundRNE32
  rw [zero_div, show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, roundEven_intCast]; simp

/-- A real that is an integer multiple of `2^k`, with `k` at least its quantum exponent, rounds to
itself. -/
theorem roundRNE32_eq_self {r : ℝ} {n : ℤ} {k : ℤ} (hr : r = n * (2 : ℝ) ^ k)
    (hk : ulpExp32 r ≤ k) : roundRNE32 r = r := by
  unfold roundRNE32
  set e := ulpExp32 r
  have h2 : (2 : ℝ) ^ k = 2 ^ (k - e) * 2 ^ e := by
    rw [← zpow_add₀ (by norm_num)]; ring_nf
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k - e = j := ⟨(k - e).toNat, by omega⟩
  have : r / (2 : ℝ) ^ e = ((n * 2 ^ j : ℤ) : ℝ) := by
    rw [hr, h2, hj]; push_cast
    rw [zpow_natCast]; field_simp
  rw [this, roundEven_intCast, ← this]
  field_simp

/-- `ulpExp32 r ≤ k` whenever `r ≠ 0`, `r = n · 2^k` with `|n| < 2^24` and `k ≥ -149`. -/
theorem ulpExp32_le_of_repr {r : ℝ} {n : ℤ} {k : ℤ} (hr : r = n * (2 : ℝ) ^ k)
    (hn : |n| < 2 ^ 24) (hk : -149 ≤ k) (h0 : r ≠ 0) : ulpExp32 r ≤ k := by
  unfold ulpExp32
  apply max_le _ hk
  have hpos : 0 < |r| := abs_pos.2 h0
  have : |r| < (2 : ℝ) ^ (k + 24) := by
    rw [hr, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) k), zpow_add₀ (by norm_num)]
    have : |(n : ℝ)| < 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hn
    have h2k := zpow_pos (show (0 : ℝ) < 2 by norm_num) k
    nlinarith
  have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hpos).1 (by exact_mod_cast this)
  omega

/-- A binary32-representable value rounds to itself. -/
theorem roundRNE32_of_repr {r : ℝ} {n : ℤ} {k : ℤ} (hr : r = n * (2 : ℝ) ^ k)
    (hn : |n| < 2 ^ 24) (hk : -149 ≤ k) : roundRNE32 r = r := by
  by_cases h0 : r = 0
  · rw [h0, roundRNE32_zero]
  exact roundRNE32_eq_self hr (ulpExp32_le_of_repr hr hn hk h0)

/-- Absolute error bound: `|roundRNE32 r - r| ≤ 2^(ulpExp32 r) / 2`. -/
theorem abs_roundRNE32_sub_le (r : ℝ) :
    |roundRNE32 r - r| ≤ (2 : ℝ) ^ ulpExp32 r / 2 := by
  unfold roundRNE32
  set e := ulpExp32 r
  have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have := abs_roundEven_sub_le (r / 2 ^ e)
  have h : (roundEven (r / 2 ^ e) : ℝ) * 2 ^ e - r =
      ((roundEven (r / 2 ^ e) : ℝ) - r / 2 ^ e) * 2 ^ e := by
    field_simp
  rw [h, abs_mul, abs_of_pos hp]
  nlinarith

/-- Relative error in the normal range: if `2^-126 ≤ |r|` then `|roundRNE32 r - r| ≤ 2^-24 |r|`. -/
theorem abs_roundRNE32_sub_le_rel {r : ℝ} (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ |r|) :
    |roundRNE32 r - r| ≤ (2 : ℝ) ^ (-24 : ℤ) * |r| := by
  have hpos : 0 < |r| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hr
  have hl : -126 ≤ Int.log 2 |r| :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hpos).1 (by exact_mod_cast hr)
  have he : ulpExp32 r = Int.log 2 |r| - 23 := by unfold ulpExp32; omega
  have hlow : (2 : ℝ) ^ Int.log 2 |r| ≤ |r| := Int.zpow_log_le_self (by norm_num) hpos
  calc |roundRNE32 r - r| ≤ (2 : ℝ) ^ ulpExp32 r / 2 := abs_roundRNE32_sub_le r
    _ = (2 : ℝ) ^ (-24 : ℤ) * 2 ^ Int.log 2 |r| := by
      rw [he, zpow_sub₀ (by norm_num), zpow_neg]; field_simp
    _ ≤ (2 : ℝ) ^ (-24 : ℤ) * |r| := by gcongr

end FPLean.Bridge
