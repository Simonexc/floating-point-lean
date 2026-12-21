import FPLean.Bridge.SpecFAdd32
import FPLean.Lemmas.RoundEven

/-!
# Sanity properties of the spec rounding `roundRNE32`

* `roundRNE32_lt_iff`: `|roundRNE32 r| < 2^128 ↔ |r| < 2^128 - 2^103` (overflow threshold).
* `roundRNE32_mem_F32`, `roundRNE32_nearest`: below the threshold, `roundRNE32 r` is a finite
  binary32 value and no finite binary32 value is closer to `r`.
-/

set_option maxRecDepth 10000

namespace FPLean.Bridge

theorem roundEven_nearest_int (x : ℝ) (k : ℤ) : |(roundEven x : ℝ) - x| ≤ |(k : ℝ) - x| := by
  have h := abs_roundEven_sub_le x
  by_cases hk : k = roundEven x
  · rw [hk]
  · have : (1 : ℝ) ≤ |(k : ℝ) - roundEven x| := by
      have : (1 : ℤ) ≤ |k - roundEven x| := Int.one_le_abs (sub_ne_zero.2 hk)
      exact_mod_cast this
    have := abs_sub_abs_le_abs_sub ((k : ℝ) - roundEven x) ((k : ℝ) - x)
    have e : (k : ℝ) - roundEven x - (k - x) = -((roundEven x : ℝ) - x) := by ring
    rw [e, abs_neg] at this
    linarith

/-- Facts about `roundRNE32` on a positive input, from its exponent bracket. -/
theorem roundRNE32_pos_facts {r : ℝ} (hr : 0 < r) :
    2 ^ Int.log 2 r ≤ r ∧ r < (2 : ℝ) ^ (Int.log 2 r + 1) ∧
      ulpExp32 r = max (Int.log 2 r - 23) (-149) ∧
      roundRNE32 r = (roundEven (r / 2 ^ ulpExp32 r) : ℝ) * 2 ^ ulpExp32 r := by
  refine ⟨Int.zpow_log_le_self (by norm_num) hr, Int.lt_zpow_succ_log_self (by norm_num) r, ?_, rfl⟩
  unfold ulpExp32; rw [abs_of_pos hr]

theorem zpow_two_pos (n : ℤ) : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n

/-- Overflow threshold, non-negative input. -/
theorem roundRNE32_lt_iff_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    roundRNE32 r < 2 ^ 128 ↔ r < 2 ^ 128 - 2 ^ 103 := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0; rw [roundRNE32_zero]; norm_num
  obtain ⟨hlo, hhi, he, hval⟩ := roundRNE32_pos_facts hpos
  set L := Int.log 2 r
  set e := ulpExp32 r
  set x := r / 2 ^ e with hx
  have hep := zpow_two_pos e
  have hz : ∀ m n : ℤ, (2 : ℝ) ^ m * 2 ^ n = 2 ^ (m + n) := fun m n => (zpow_add₀ (by norm_num) m n).symm
  have hzn : ∀ n : ℕ, (2 : ℝ) ^ (n : ℤ) = 2 ^ n := fun n => zpow_natCast 2 n
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hL : 127 ≤ L := by
      have : (2 : ℝ) ^ (127 : ℤ) ≤ r := by
        rw [zpow_ofNat]; linarith [show (2 : ℝ) ^ 127 = 2 ^ 128 - 2 ^ 127 by norm_num,
          show (2 : ℝ) ^ 103 ≤ 2 ^ 127 by norm_num]
      exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hpos).1 (by exact_mod_cast this)
    have heL : e = L - 23 := by rw [he]; omega
    rw [hval] at h
    by_cases hL128 : 128 ≤ L
    · -- n ≥ 2^23, value ≥ 2^L ≥ 2^128
      have hx23 : ((2 ^ 23 : ℤ) : ℝ) ≤ x := by
        rw [hx, le_div_iff₀ hep, heL]
        calc ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (L - 23) = 2 ^ ((23 : ℤ) + (L - 23)) := by
              rw [← hz, zpow_ofNat]; push_cast; ring
          _ = 2 ^ L := by ring_nf
          _ ≤ r := hlo
      have hn := le_roundEven_of_le hx23
      have : (2 : ℝ) ^ (128 : ℕ) ≤ (roundEven x : ℝ) * 2 ^ e := by
        calc (2 : ℝ) ^ (128 : ℕ) ≤ 2 ^ L := by
              rw [← hzn]; exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hL128)
          _ = ((2 ^ 23 : ℤ) : ℝ) * 2 ^ e := by
              rw [heL, show (((2 : ℤ) ^ 23 : ℤ) : ℝ) = 2 ^ ((23 : ℕ) : ℤ) by rw [hzn]; push_cast; ring,
                hz]; ring_nf
          _ ≤ (roundEven x : ℝ) * 2 ^ e := by
              apply mul_le_mul_of_nonneg_right _ hep.le; exact_mod_cast hn
      norm_num at this; linarith
    · have hL127 : L = 127 := by omega
      have he104 : e = 104 := by omega
      have hx24 : (2 : ℝ) ^ 24 - 1 / 2 ≤ x := by
        rw [hx, he104, le_div_iff₀ (by positivity), zpow_ofNat]
        norm_num at hc ⊢; linarith
      have hn : (2 ^ 24 : ℤ) ≤ roundEven x := by
        rcases hx24.eq_or_lt with heq | hlt
        · rw [← heq, show (2 : ℝ) ^ 24 - 1 / 2 = (((2 ^ 24 - 1 : ℤ)) : ℝ) + 1 / 2 by push_cast; ring,
            roundEven_tie]
          have : ¬ Even ((2 : ℤ) ^ 24 - 1) := by decide
          rw [if_neg this]; omega
        · have := abs_roundEven_sub_le x
          rw [abs_le] at this
          have : ((2 ^ 24 - 1 : ℤ) : ℝ) < roundEven x := by push_cast; linarith
          have : (2 ^ 24 - 1 : ℤ) < roundEven x := by exact_mod_cast this
          omega
      have : (2 : ℝ) ^ (128 : ℕ) ≤ (roundEven x : ℝ) * 2 ^ e := by
        rw [he104, zpow_ofNat]
        have : ((2 ^ 24 : ℤ) : ℝ) ≤ roundEven x := by exact_mod_cast hn
        calc (2 : ℝ) ^ (128 : ℕ) = ((2 ^ 24 : ℤ) : ℝ) * 2 ^ 104 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
      norm_num at this; linarith
  · intro h
    have hL : L ≤ 127 := by
      have : r < (2 : ℝ) ^ (128 : ℤ) := by rw [zpow_ofNat]; linarith [show (0 : ℝ) < 2 ^ 103 by norm_num]
      have := (Int.lt_zpow_iff_log_lt (b := 2) (x := 128) (by norm_num) hpos).1 (by exact_mod_cast this)
      omega
    rw [hval]
    have hxlt : x < ((2 ^ 24 : ℤ) : ℝ) := by
      rw [hx, div_lt_iff₀ hep]
      calc r < 2 ^ (L + 1) := hhi
        _ ≤ 2 ^ ((24 : ℕ) + e) := zpow_le_zpow_right₀ (by norm_num) (by rw [he]; push_cast; omega)
        _ = _ := by rw [← hz, hzn]; push_cast; ring
    have hn := roundEven_le_of_lt hxlt
    by_cases hL127 : L = 127
    · have he104 : e = 104 := by rw [he]; omega
      have hx' : x < 2 ^ 24 - 1 / 2 := by
        rw [hx, he104, div_lt_iff₀ (by positivity), zpow_ofNat]
        norm_num at h ⊢; linarith
      have : roundEven x ≤ 2 ^ 24 - 1 := by
        have := abs_roundEven_sub_le x
        rw [abs_le] at this
        have : (roundEven x : ℝ) < ((2 ^ 24 : ℤ) : ℝ) := by push_cast; linarith
        have : roundEven x < 2 ^ 24 := by exact_mod_cast this
        omega
      have : (roundEven x : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast this
      rw [he104, zpow_ofNat]
      calc (roundEven x : ℝ) * 2 ^ 104 ≤ (2 ^ 24 - 1) * 2 ^ 104 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ < 2 ^ 128 := by norm_num
    · have he103 : e ≤ 103 := by rw [he]; omega
      have : (roundEven x : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
      calc (roundEven x : ℝ) * 2 ^ e ≤ 2 ^ 24 * 2 ^ (103 : ℤ) := by
            apply mul_le_mul this (zpow_le_zpow_right₀ (by norm_num) he103) hep.le (by norm_num)
        _ < 2 ^ 128 := by rw [zpow_ofNat]; norm_num

theorem roundRNE32_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ roundRNE32 t := by
  unfold roundRNE32
  have : (0 : ℤ) ≤ roundEven (t / 2 ^ ulpExp32 t) :=
    le_roundEven_of_le (by push_cast; exact div_nonneg ht (zpow_two_pos _).le)
  have : (0 : ℝ) ≤ roundEven (t / 2 ^ ulpExp32 t) := by exact_mod_cast this
  exact mul_nonneg this (zpow_two_pos _).le

theorem abs_roundRNE32 (r : ℝ) : |roundRNE32 r| = roundRNE32 |r| := by
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (roundRNE32_nonneg_of_nonneg h)]
  · have h' : 0 ≤ -r := by linarith
    have e : roundRNE32 r = -roundRNE32 (-r) := by
      rw [← roundRNE32_neg, neg_neg]
    rw [abs_of_neg h, e, abs_neg, abs_of_nonneg (roundRNE32_nonneg_of_nonneg h')]

/-- **Overflow threshold.** `|roundRNE32 r| < 2^128 ↔ |r| < 2^128 - 2^103 = 2^128 (1 - 2^-25)`. -/
theorem roundRNE32_lt_iff (r : ℝ) : |roundRNE32 r| < 2 ^ 128 ↔ |r| < 2 ^ 128 - 2 ^ 103 := by
  rw [abs_roundRNE32]; exact roundRNE32_lt_iff_of_nonneg (abs_nonneg r)

/-- Positive-input core facts: `roundRNE32 r = n · 2^e` with `n` bounded, normal when `e > -149`. -/
theorem roundRNE32_pos_core {r : ℝ} (hr : 0 < r) :
    0 ≤ roundEven (r / 2 ^ ulpExp32 r) ∧ roundEven (r / 2 ^ ulpExp32 r) ≤ 2 ^ 24 ∧
      -149 ≤ ulpExp32 r ∧
      (ulpExp32 r ≠ -149 → ulpExp32 r = Int.log 2 r - 23 ∧ 2 ^ 23 ≤ roundEven (r / 2 ^ ulpExp32 r)) := by
  obtain ⟨hlo, hhi, he, _⟩ := roundRNE32_pos_facts hr
  set e := ulpExp32 r
  have hep := zpow_two_pos e
  have hz : ∀ m n : ℤ, (2 : ℝ) ^ m * 2 ^ n = 2 ^ (m + n) :=
    fun m n => (zpow_add₀ (by norm_num) m n).symm
  refine ⟨le_roundEven_of_le (by push_cast; exact div_nonneg hr.le hep.le), ?_, by rw [he]; omega, ?_⟩
  · apply roundEven_le_of_lt
    rw [div_lt_iff₀ hep]
    calc r < 2 ^ (Int.log 2 r + 1) := hhi
      _ ≤ 2 ^ ((24 : ℤ) + e) := zpow_le_zpow_right₀ (by norm_num) (by rw [he]; omega)
      _ = _ := by rw [← hz, zpow_ofNat]; push_cast; ring
  · intro hne
    have heq : e = Int.log 2 r - 23 := by rw [he]; omega
    refine ⟨heq, le_roundEven_of_le ?_⟩
    rw [le_div_iff₀ hep]
    calc (((2 : ℤ) ^ 23 : ℤ) : ℝ) * 2 ^ e = 2 ^ ((23 : ℤ) + e) := by
          rw [← hz, zpow_ofNat]; push_cast; ring
      _ = 2 ^ Int.log 2 r := by rw [heq]; ring_nf
      _ ≤ r := hlo

theorem neg_mem_F32 {z : ℝ} (hz : z ∈ F32) : -z ∈ F32 := by
  obtain ⟨m, k, hm, hk1, hk2, rfl⟩ := hz
  exact ⟨-m, k, by rwa [abs_neg], hk1, hk2, by push_cast; ring⟩

theorem roundRNE32_mem_F32_pos {r : ℝ} (hr : 0 < r) (h : roundRNE32 r < 2 ^ 128) :
    roundRNE32 r ∈ F32 := by
  obtain ⟨h0, h24, he149, hnorm⟩ := roundRNE32_pos_core hr
  obtain ⟨_, _, _, hval⟩ := roundRNE32_pos_facts hr
  set e := ulpExp32 r
  set n := roundEven (r / 2 ^ e)
  have hep := zpow_two_pos e
  rw [hval] at h ⊢
  have he104 : e ≤ 104 := by
    by_contra hc
    have hn := (hnorm (by omega)).2
    have : (2 : ℝ) ^ (128 : ℤ) ≤ (n : ℝ) * 2 ^ e := by
      calc (2 : ℝ) ^ (128 : ℤ) = ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (105 : ℤ) := by
            rw [zpow_ofNat, zpow_ofNat]; norm_num
        _ ≤ (n : ℝ) * 2 ^ e := mul_le_mul (by exact_mod_cast hn)
            (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    rw [zpow_ofNat] at this; linarith
  by_cases hn24 : n = 2 ^ 24
  · refine ⟨2 ^ 23, e + 1, by norm_num, by omega, ?_, ?_⟩
    · by_contra hc
      have : (2 : ℝ) ^ (128 : ℤ) ≤ (n : ℝ) * 2 ^ e := by
        rw [hn24]
        calc (2 : ℝ) ^ (128 : ℤ) = ((2 ^ 24 : ℤ) : ℝ) * 2 ^ (104 : ℤ) := by
              rw [zpow_ofNat, zpow_ofNat]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
              (by positivity)
      rw [zpow_ofNat] at this; linarith
    · rw [hn24, zpow_add₀ (by norm_num)]; push_cast; ring
  · exact ⟨n, e, by rw [abs_of_nonneg h0]; omega, he149, he104, rfl⟩

theorem roundRNE32_nearest_pos {r : ℝ} (hr : 0 < r) {z : ℝ} (hz : z ∈ F32) :
    |r - roundRNE32 r| ≤ |r - z| := by
  obtain ⟨m, k, hm, hk1, _, rfl⟩ := hz
  obtain ⟨hlo, _, he, hval⟩ := roundRNE32_pos_facts hr
  set e := ulpExp32 r
  set x := r / 2 ^ e with hx
  have hep := zpow_two_pos e
  have hrx : r = x * 2 ^ e := by rw [hx]; field_simp
  have hgrid : ∀ j : ℤ, |r - roundRNE32 r| ≤ |r - j * 2 ^ e| := by
    intro j
    rw [hval, hrx, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hep, abs_sub_comm x,
      abs_sub_comm x]
    exact mul_le_mul_of_nonneg_right (roundEven_nearest_int x j) hep.le
  by_cases hke : e ≤ k
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k - e = d := ⟨(k - e).toNat, by omega⟩
    have : (m : ℝ) * 2 ^ k = ((m * 2 ^ d : ℤ) : ℝ) * 2 ^ e := by
      rw [show k = d + e by omega, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
    rw [this]; exact hgrid _
  · -- `z` is below the binade of `r`
    have hnorm : e = Int.log 2 r - 23 := by rw [he]; omega
    have hzlt : (m : ℝ) * 2 ^ k < 2 ^ Int.log 2 r := by
      have hm' : (m : ℝ) < 2 ^ 24 := by
        have : m < 2 ^ 24 := lt_of_le_of_lt (le_abs_self m) hm
        exact_mod_cast this
      calc (m : ℝ) * 2 ^ k ≤ |(m : ℝ)| * 2 ^ k :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_two_pos k).le
        _ < 2 ^ 24 * 2 ^ k := by
            apply mul_lt_mul_of_pos_right _ (zpow_two_pos k)
            rw [← Int.cast_abs]; exact_mod_cast hm
        _ ≤ 2 ^ 24 * 2 ^ (e - 1) := mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
        _ = 2 ^ Int.log 2 r := by
            rw [← zpow_ofNat, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hg := hgrid (2 ^ 23)
    have : (((2 : ℤ) ^ 23 : ℤ) : ℝ) * 2 ^ e = 2 ^ Int.log 2 r := by
      rw [hnorm]; push_cast
      rw [show (8388608 : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [this, abs_of_nonneg (show (0 : ℝ) ≤ r - 2 ^ Int.log 2 r by linarith)] at hg
    rw [abs_of_pos (show (0 : ℝ) < r - m * 2 ^ k by linarith) (a := r - m * 2 ^ k)]
    linarith

/-- **Spec sanity: membership.** Below the overflow threshold `roundRNE32 r` is a finite binary32
value. -/
theorem roundRNE32_mem_F32 (r : ℝ) (h : |r| < 2 ^ 128 - 2 ^ 103) : roundRNE32 r ∈ F32 := by
  have h' := (roundRNE32_lt_iff r).2 h
  rcases lt_trichotomy r 0 with hn | h0 | hp
  · have e : roundRNE32 r = -roundRNE32 (-r) := by rw [← roundRNE32_neg, neg_neg]
    rw [e]; apply neg_mem_F32
    apply roundRNE32_mem_F32_pos (by linarith)
    rw [e, abs_neg, abs_of_nonneg (roundRNE32_nonneg_of_nonneg (by linarith))] at h'; exact h'
  · subst h0; rw [roundRNE32_zero]; exact ⟨0, -149, by norm_num, le_rfl, by norm_num, by simp⟩
  · apply roundRNE32_mem_F32_pos hp
    rw [abs_of_nonneg (roundRNE32_nonneg_of_nonneg hp.le)] at h'; exact h'

/-- **Spec sanity: nearest.** No finite binary32 value is closer to `r` than `roundRNE32 r`. -/
theorem roundRNE32_nearest (r : ℝ) {z : ℝ} (hz : z ∈ F32) : |r - roundRNE32 r| ≤ |r - z| := by
  rcases lt_trichotomy r 0 with hn | h0 | hp
  · have e : roundRNE32 r = -roundRNE32 (-r) := by rw [← roundRNE32_neg, neg_neg]
    have := roundRNE32_nearest_pos (r := -r) (by linarith) (neg_mem_F32 hz)
    rw [e]
    calc |r - -roundRNE32 (-r)| = |-r - roundRNE32 (-r)| := by rw [← abs_neg]; ring_nf
      _ ≤ |-r - -z| := this
      _ = |r - z| := by rw [← abs_neg]; ring_nf
  · subst h0; rw [roundRNE32_zero]; simp
  · exact roundRNE32_nearest_pos hp hz

theorem neg_evenF32 {y : ℝ} (hy : EvenF32 y) : EvenF32 (-y) := by
  obtain ⟨m, k, h1, h2, h3, h4, h5, rfl⟩ := hy
  exact ⟨-m, k, by rwa [abs_neg], h2, h3, by rwa [abs_neg], h5.neg, by push_cast; ring⟩

theorem roundRNE32_tieEven_pos {r : ℝ} (hr : 0 < r) (hlt : roundRNE32 r < 2 ^ 128) {z : ℝ}
    (hz : z ∈ F32) (hne : z ≠ roundRNE32 r) (heq : |r - z| = |r - roundRNE32 r|) :
    EvenF32 (roundRNE32 r) := by
  obtain ⟨m, k, hm, hk1, _, rfl⟩ := hz
  obtain ⟨hlo, _, he, hval⟩ := roundRNE32_pos_facts hr
  obtain ⟨h0, h24, he149, hnorm⟩ := roundRNE32_pos_core hr
  set e := ulpExp32 r
  set x := r / 2 ^ e with hx
  set n := roundEven x with hn
  have hep := zpow_two_pos e
  have hrx : r = x * 2 ^ e := by rw [hx]; field_simp
  -- `n` is even
  have hn_even : Even n := by
    by_cases hke : e ≤ k
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, k - e = d := ⟨(k - e).toNat, by omega⟩
      set j : ℤ := m * 2 ^ d
      have hz' : (m : ℝ) * 2 ^ k = (j : ℝ) * 2 ^ e := by
        rw [show k = d + e by omega, zpow_add₀ (by norm_num), zpow_natCast]; simp [j]; ring
      rw [hz', hval] at heq hne
      have hjn : j ≠ n := fun h => hne (by rw [h])
      have heq' : |x - j| = |x - n| := by
        rw [hrx, ← sub_mul, ← sub_mul, abs_mul, abs_mul] at heq
        exact mul_right_cancel₀ (abs_pos.2 hep.ne').ne' heq
      have hxn := abs_roundEven_sub_le x
      rw [← hn, abs_sub_comm] at hxn
      have hxj : |x - j| ≤ 1 / 2 := heq' ▸ hxn
      rw [abs_le] at hxn hxj
      have hdist : (n : ℝ) - j = 1 ∨ (j : ℝ) - n = 1 := by
        have h1 : |n - j| ≤ 1 := by
          have : |(n : ℝ) - j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          exact_mod_cast this
        have h2 : n - j ≠ 0 := sub_ne_zero.2 (Ne.symm hjn)
        rcases abs_le.1 h1 with ⟨h3, h4⟩
        have : n - j = 1 ∨ n - j = -1 := by omega
        rcases this with h | h
        · left; exact_mod_cast h
        · right; have : j - n = 1 := by omega
          exact_mod_cast this
      rcases hdist with hd1 | hd1
      · -- n = j + 1, tie at j + 1/2
        have hxt : x = (j : ℝ) + 1 / 2 := by
          have : |x - j| = |x - n| := heq'
          rw [show (n : ℝ) = j + 1 by linarith] at this
          rcases abs_eq_abs.1 this with h | h <;> linarith
        have := roundEven_tie j
        rw [← hxt, ← hn] at this
        split_ifs at this with hje
        · exfalso; have : (n : ℝ) = j := by exact_mod_cast this
          linarith
        · rw [this]; rw [Int.not_even_iff_odd] at hje; exact hje.add_one
      · -- j = n + 1, tie at n + 1/2
        have hxt : x = (n : ℝ) + 1 / 2 := by
          have : |x - j| = |x - n| := heq'
          rw [show (j : ℝ) = n + 1 by linarith] at this
          rcases abs_eq_abs.1 this with h | h <;> linarith
        have := roundEven_tie n
        rw [← hxt, ← hn] at this
        split_ifs at this with hne2
        · exact hne2
        · exfalso; omega
    · -- `z` below the binade: strictly farther (contradiction)
      exfalso
      have hnormE : e = Int.log 2 r - 23 := by rw [he]; omega
      have hzlt : (m : ℝ) * 2 ^ k < 2 ^ Int.log 2 r := by
        calc (m : ℝ) * 2 ^ k ≤ |(m : ℝ)| * 2 ^ k :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_two_pos k).le
          _ < 2 ^ 24 * 2 ^ k := by
              apply mul_lt_mul_of_pos_right _ (zpow_two_pos k)
              rw [← Int.cast_abs]; exact_mod_cast hm
          _ ≤ 2 ^ 24 * 2 ^ (e - 1) := mul_le_mul_of_nonneg_left
              (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
          _ = 2 ^ Int.log 2 r := by
              rw [← zpow_ofNat, ← zpow_add₀ (by norm_num)]; congr 1; omega
      have hg : |r - roundRNE32 r| ≤ |r - (((2 : ℤ) ^ 23 : ℤ) : ℝ) * 2 ^ e| := by
        rw [hval, hrx, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hep, abs_sub_comm x,
          abs_sub_comm x]
        exact mul_le_mul_of_nonneg_right (roundEven_nearest_int x _) hep.le
      have : (((2 : ℤ) ^ 23 : ℤ) : ℝ) * 2 ^ e = 2 ^ Int.log 2 r := by
        rw [hnormE]; push_cast
        rw [show (8388608 : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        congr 1; omega
      rw [this, abs_of_nonneg (show (0 : ℝ) ≤ r - 2 ^ Int.log 2 r by linarith)] at hg
      rw [abs_of_pos (show (0 : ℝ) < r - m * 2 ^ k by linarith) (a := r - m * 2 ^ k)] at heq
      linarith
  -- canonical representation with even significand
  rw [hval] at hlt ⊢
  have he104 : e ≤ 104 := by
    by_contra hc
    have hn23 := (hnorm (by omega)).2
    have : (2 : ℝ) ^ (128 : ℤ) ≤ (n : ℝ) * 2 ^ e := by
      calc (2 : ℝ) ^ (128 : ℤ) = ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (105 : ℤ) := by
            rw [zpow_ofNat, zpow_ofNat]; norm_num
        _ ≤ (n : ℝ) * 2 ^ e := mul_le_mul (by exact_mod_cast hn23)
            (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    rw [zpow_ofNat] at this; linarith
  by_cases hn24 : n = 2 ^ 24
  · refine ⟨2 ^ 23, e + 1, by norm_num, by omega, ?_, Or.inl (by norm_num), by decide, ?_⟩
    · by_contra hc
      have : (2 : ℝ) ^ (128 : ℤ) ≤ (n : ℝ) * 2 ^ e := by
        rw [hn24]
        calc (2 : ℝ) ^ (128 : ℤ) = ((2 ^ 24 : ℤ) : ℝ) * 2 ^ (104 : ℤ) := by
              rw [zpow_ofNat, zpow_ofNat]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
              (by positivity)
      rw [zpow_ofNat] at this; linarith
    · rw [hn24, zpow_add₀ (by norm_num)]; push_cast; ring
  · refine ⟨n, e, by rw [abs_of_nonneg h0]; omega, he149, he104, ?_, hn_even, rfl⟩
    by_cases hb : e = -149
    · exact Or.inr hb
    · left; rw [abs_of_nonneg h0]; exact (hnorm hb).2

/-- **Spec sanity: ties to even.** -/
theorem roundRNE32_tieEven (r : ℝ) (h : |r| < 2 ^ 128 - 2 ^ 103) {z : ℝ} (hz : z ∈ F32)
    (hne : z ≠ roundRNE32 r) (heq : |r - z| = |r - roundRNE32 r|) : EvenF32 (roundRNE32 r) := by
  have h' := (roundRNE32_lt_iff r).2 h
  rcases lt_trichotomy r 0 with hn | h0 | hp
  · have e : roundRNE32 r = -roundRNE32 (-r) := by rw [← roundRNE32_neg, neg_neg]
    rw [e] at hne heq h' ⊢
    apply neg_evenF32
    rw [abs_neg, abs_of_nonneg (roundRNE32_nonneg_of_nonneg (by linarith))] at h'
    refine roundRNE32_tieEven_pos (r := -r) (by linarith) h' (neg_mem_F32 hz)
      (fun h2 => hne (by rw [← h2, neg_neg])) ?_
    calc |-r - -z| = |r - z| := by rw [← abs_neg]; ring_nf
      _ = |r - -roundRNE32 (-r)| := heq
      _ = |-r - roundRNE32 (-r)| := by rw [← abs_neg]; ring_nf
  · subst h0
    rw [roundRNE32_zero]
    exact ⟨0, -149, by norm_num, le_rfl, by norm_num, Or.inr rfl, by decide, by simp⟩
  · rw [abs_of_nonneg (roundRNE32_nonneg_of_nonneg hp.le)] at h'
    exact roundRNE32_tieEven_pos hp h' hz hne heq

end FPLean.Bridge
