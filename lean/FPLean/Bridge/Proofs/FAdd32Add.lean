import FPLean.Bridge.Proofs.FAdd32Round

/-!
# AlphaProof `addFiniteDyadic` (binary32, RNE): exact alignment, then `roundDyadic`

`addFiniteDyadic32_spec`: for two finite non-zero binary32 operands given as AlphaProof's
unpacked `(sign, sig, exp2)`, the result decodes to `roundRNE32` of the exact real sum when
that is below `2^128`, and is the correctly signed infinity otherwise.
-/

set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Bridge

open AsmCore Arm64

/-- The finite/overflow contract of a binary32 result `r` for the exact real value `s`. -/
def FinGoal (s : ℝ) (r : ℕ × BitVec 32) : Prop :=
  (|roundRNE32 s| < 2 ^ 128 →
      IsFinite32 (BitVec.ofNat 32 r.1) ∧ toReal32 (BitVec.ofNat 32 r.1) = roundRNE32 s) ∧
    (2 ^ 128 ≤ |roundRNE32 s| → r = (fpFormat32.packInf (decide (s < 0)), fpsrOFC ||| fpsrIXC))

theorem roundRNE32_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ roundRNE32 t := by
  unfold roundRNE32
  have hp : (0 : ℝ) < 2 ^ ulpExp32 t := zpow_pos (by norm_num) _
  have : (0 : ℤ) ≤ roundEven (t / 2 ^ ulpExp32 t) :=
    le_roundEven_of_le (by push_cast; exact div_nonneg ht hp.le)
  have : (0 : ℝ) ≤ roundEven (t / 2 ^ ulpExp32 t) := by exact_mod_cast this
  positivity

theorem rd_finish (σ : Bool) (sig : ℕ) (E : ℤ) (st : Bool) (t s : ℝ) (hsig : 0 < sig)
    (ht : if st then (sig : ℝ) * 2 ^ E < t ∧ t < (sig + 1) * 2 ^ E else t = sig * 2 ^ E)
    (hst : st = true → 2 ^ 25 ≤ sig ∧ -149 ≤ E) (hs : s = sgn σ * t) :
    FinGoal s (roundDyadic fpFormat32 .RNE σ sig E st) := by
  obtain ⟨h1, h2⟩ := roundDyadic32_spec σ sig E st t hsig ht hst
  have htpos : 0 < t := by
    have : (0 : ℝ) < sig * 2 ^ E := by positivity
    cases st <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ht
    · rw [ht]; exact this
    · linarith [ht.1]
  have hr : roundRNE32 s = sgn σ * roundRNE32 t := by
    rw [hs]; cases σ <;> simp [sgn, roundRNE32_neg]
  have habs : |roundRNE32 s| = roundRNE32 t := by
    rw [hr, abs_sgn_mul, abs_of_nonneg (roundRNE32_nonneg htpos.le)]
  have hneg : decide (s < 0) = σ := by
    rw [hs]; cases σ <;> simp [sgn, htpos, htpos.le]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [habs] at h; rw [hr]; exact h1 h
  · rw [habs] at h; rw [hneg]; exact h2 h

theorem zero_finish : FinGoal 0 (fpFormat32.packZero (FpRoundMode.RNE == FpRoundMode.RTN), 0#32) := by
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · have e : (FpRoundMode.RNE == FpRoundMode.RTN) = false := rfl
    rw [e, roundRNE32_zero]
    refine ⟨isFinite32_pack false 0 0 (by norm_num) (by norm_num), ?_⟩
    rw [FpFormat.packZero, toReal32_pack false 0 0 (by norm_num) (by norm_num)]; simp
  · rw [roundRNE32_zero] at h; norm_num at h

/-- The common shape of `addFiniteDyadic` after alignment: larger-exponent significand `A`,
aligned smaller significand `Bs` (exact value `Bs + θ`, `θ ∈ [0,1)`, `θ ≠ 0 ↔ st`), at exponent `E`. -/
theorem addCore (s1 s2 : Bool) (A Bs : ℕ) (E : ℤ) (st : Bool) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hθst : θ = 0 ↔ st = false) (hA : 0 < A)
    (hst : st = true → 2 ^ 25 + Bs + 1 ≤ A ∧ -149 ≤ E) :
    FinGoal (sgn s1 * A * 2 ^ E + sgn s2 * (Bs + θ) * 2 ^ E)
      (if (s1 == s2) = true then roundDyadic fpFormat32 .RNE s1 (A + Bs) E st
       else if (!st) = true then
         (if (A == Bs) = true then (fpFormat32.packZero (FpRoundMode.RNE == FpRoundMode.RTN), 0#32)
          else if A > Bs then roundDyadic fpFormat32 .RNE s1 (A - Bs) E false
          else roundDyadic fpFormat32 .RNE s2 (Bs - A) E false)
       else roundDyadic fpFormat32 .RNE s1 (A - Bs - 1) E true) := by
  have hE : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) _
  by_cases hss : s1 = s2
  · subst hss
    simp only [beq_self_eq_true, ite_true]
    apply rd_finish s1 (A + Bs) E st ((A + Bs + θ) * 2 ^ E) _ (by omega)
    · cases st
      · simp only [Bool.false_eq_true, ite_false]
        rw [(hθst.2 rfl)]; push_cast; ring
      · simp only [ite_true]; push_cast
        have : θ ≠ 0 := fun h => by have := hθst.1 h; simp at this
        have : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm this)
        constructor <;> nlinarith
    · intro h; obtain ⟨h1, h2⟩ := hst h; exact ⟨by omega, h2⟩
    · cases s1 <;> simp [sgn] <;> ring
  · have hne : (s1 == s2) = false := by simpa using hss
    have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
    subst hs2
    simp only [hne, Bool.false_eq_true, ite_false]
    have hsg : sgn (!s1) = - sgn s1 := by cases s1 <;> simp [sgn]
    cases st
    · have hθ : θ = 0 := hθst.2 rfl
      subst hθ
      simp only [Bool.not_false, ite_true]
      by_cases heq : A = Bs
      · subst heq
        simp only [beq_self_eq_true, ite_true]
        have : sgn s1 * A * 2 ^ E + sgn (!s1) * (A + 0) * 2 ^ E = 0 := by rw [hsg]; ring
        rw [this]; exact zero_finish
      · have : (A == Bs) = false := by simpa using heq
        simp only [this, Bool.false_eq_true, ite_false]
        by_cases hgt : A > Bs
        · simp only [hgt, ite_true]
          apply rd_finish s1 (A - Bs) E false (((A - Bs : ℕ) : ℝ) * 2 ^ E) _ (by omega)
            (by simp) (by simp)
          rw [hsg, Nat.cast_sub hgt.le]; ring
        · simp only [hgt, ite_false]
          apply rd_finish (!s1) (Bs - A) E false (((Bs - A : ℕ) : ℝ) * 2 ^ E) _ (by omega)
            (by simp) (by simp)
          rw [hsg, Nat.cast_sub (by omega)]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨hA2, hE2⟩ := hst rfl
      have : θ ≠ 0 := fun h => by have := hθst.1 h; simp at this
      have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm this)
      apply rd_finish s1 (A - Bs - 1) E true ((A - Bs - θ) * 2 ^ E) _ (by omega)
      · simp only [ite_true]
        have hc : ((A - Bs - 1 : ℕ) : ℝ) = A - Bs - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [hc]; constructor <;> nlinarith
      · intro _; exact ⟨by omega, hE2⟩
      · rw [hsg]; ring

theorem addFiniteDyadic_swap (fmt : FpFormat) (rm : FpRoundMode) (sA : Bool) (mA : ℕ) (eA : ℤ)
    (sB : Bool) (mB : ℕ) (eB : ℤ) (h : eA < eB) :
    addFiniteDyadic fmt rm sA mA eA sB mB eB = addFiniteDyadic fmt rm sB mB eB sA mA eA := by
  simp only [addFiniteDyadic, ge_iff_le, not_le.2 h, le_of_lt h, ite_true, ite_false]

/-- **Lemma A** (ordered operands). -/
theorem addOrdered (s1 : Bool) (m1 : ℕ) (e1 : ℤ) (s2 : Bool) (m2 : ℕ) (e2 : ℤ) (h : e2 ≤ e1)
    (hm1 : 0 < m1) (hm2lt : m2 < 2 ^ 24) (he2 : -149 ≤ e2) (hn1 : 2 ^ 23 ≤ m1 ∨ e1 = -149) :
    FinGoal (sgn s1 * m1 * 2 ^ e1 + sgn s2 * m2 * 2 ^ e2)
      (addFiniteDyadic fpFormat32 .RNE s1 m1 e1 s2 m2 e2) := by
  have two0 : (0 : ℝ) < 2 := by norm_num
  simp only [addFiniteDyadic, ge_iff_le, h, ite_true, fpFormat32_fracBits]
  norm_num only
  obtain ⟨d, hd⟩ : ∃ d : ℕ, e1 - e2 = d := ⟨(e1 - e2).toNat, by omega⟩
  rw [hd, Int.toNat_natCast]
  by_cases hdl : d ≤ 52
  · simp only [hdl, ite_true]
    have key := addCore s1 s2 (m1 <<< d) m2 e2 false 0 le_rfl one_pos (by simp)
      (by rw [Nat.shiftLeft_eq]; positivity) (by simp)
    have hv : sgn s1 * m1 * 2 ^ e1 + sgn s2 * m2 * 2 ^ e2 =
        sgn s1 * ((m1 <<< d : ℕ) : ℝ) * 2 ^ e2 + sgn s2 * ((m2 : ℝ) + 0) * 2 ^ e2 := by
      rw [Nat.shiftLeft_eq, show e1 = e2 + d by omega, zpow_add₀ two0.ne', zpow_natCast]
      push_cast; ring
    rw [hv]; exact key
  · simp only [hdl, ite_false]
    set rs := d - 52 with hrs
    have hrs1 : 1 ≤ rs := by omega
    have hBs : (if rs > 256 then 0 else m2 >>> rs) = m2 / 2 ^ rs := by
      split_ifs with hr
      · symm; apply Nat.div_eq_of_lt
        calc m2 < 2 ^ 24 := hm2lt
          _ ≤ 2 ^ rs := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [Nat.shiftRight_eq_div_pow]
    have hSt : (if rs > 256 then m2 != 0 else m2 &&& 1 <<< rs - 1 != 0) = (m2 % 2 ^ rs != 0) := by
      split_ifs with hr
      · rw [Nat.mod_eq_of_lt]
        calc m2 < 2 ^ 24 := hm2lt
          _ ≤ 2 ^ rs := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    rw [hBs, hSt]
    have hpr : (0 : ℝ) < 2 ^ rs := by positivity
    have hmod : m2 % 2 ^ rs < 2 ^ rs := Nat.mod_lt _ (by positivity)
    have hm1n : 2 ^ 23 ≤ m1 := by rcases hn1 with h1 | h1 <;> [exact h1; omega]
    have key := addCore s1 s2 (m1 <<< 52) (m2 / 2 ^ rs) (e1 - 52) (m2 % 2 ^ rs != 0)
      ((m2 % 2 ^ rs : ℕ) / (2 : ℝ) ^ rs) (by positivity)
      (by rw [div_lt_one hpr]; exact_mod_cast hmod)
      (by
        constructor
        · intro h0
          have : ((m2 % 2 ^ rs : ℕ) : ℝ) = 0 := by
            rcases div_eq_zero_iff.1 h0 with h0 | h0
            · exact h0
            · exact absurd h0 hpr.ne'
          have : m2 % 2 ^ rs = 0 := by exact_mod_cast this
          simp [this]
        · intro h0; simp at h0; simp [h0])
      (by rw [Nat.shiftLeft_eq]; positivity)
      (by
        intro _
        refine ⟨?_, by omega⟩
        have : m2 / 2 ^ rs ≤ m2 := Nat.div_le_self _ _
        have : 2 ^ 23 * 2 ^ 52 ≤ m1 * 2 ^ 52 := Nat.mul_le_mul_right _ hm1n
        rw [Nat.shiftLeft_eq]; omega)
    have hv : sgn s1 * m1 * (2 : ℝ) ^ e1 + sgn s2 * m2 * (2 : ℝ) ^ e2 =
        sgn s1 * ((m1 <<< 52 : ℕ) : ℝ) * 2 ^ (e1 - 52) +
          sgn s2 * (((m2 / 2 ^ rs : ℕ) : ℝ) + ((m2 % 2 ^ rs : ℕ) : ℝ) / 2 ^ rs) * 2 ^ (e1 - 52) := by
      have hm2 : (m2 : ℝ) = ((m2 / 2 ^ rs : ℕ) : ℝ) * 2 ^ rs + ((m2 % 2 ^ rs : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod' m2 (2 ^ rs)).symm
      have he1 : (2 : ℝ) ^ e1 = 2 ^ 52 * 2 ^ (e1 - 52) := by
        rw [← zpow_natCast, ← zpow_add₀ two0.ne']; congr 1; push_cast; ring
      have he2 : (2 : ℝ) ^ e2 * 2 ^ rs = 2 ^ (e1 - 52) := by
        rw [← zpow_natCast, ← zpow_add₀ two0.ne']; congr 1; rw [hrs]; push_cast; omega
      rw [Nat.shiftLeft_eq, he1, hm2, ← he2]
      push_cast; field_simp; ring
    rw [hv]; exact key

/-- **Lemma A.** `addFiniteDyadic` on two finite non-zero binary32 operands. -/
theorem addFiniteDyadic32_spec (sA : Bool) (mA : ℕ) (eA : ℤ) (sB : Bool) (mB : ℕ) (eB : ℤ)
    (hA : 0 < mA) (hB : 0 < mB) (hAlt : mA < 2 ^ 24) (hBlt : mB < 2 ^ 24)
    (heA : -149 ≤ eA) (heB : -149 ≤ eB) (hnA : 2 ^ 23 ≤ mA ∨ eA = -149)
    (hnB : 2 ^ 23 ≤ mB ∨ eB = -149) :
    FinGoal (sgn sA * mA * 2 ^ eA + sgn sB * mB * 2 ^ eB)
      (addFiniteDyadic fpFormat32 .RNE sA mA eA sB mB eB) := by
  by_cases h : eB ≤ eA
  · exact addOrdered sA mA eA sB mB eB h hA hBlt heB hnA
  · rw [addFiniteDyadic_swap _ _ _ _ _ _ _ _ (by omega), add_comm]
    exact addOrdered sB mB eB sA mA eA (by omega) hB hAlt heA hnB

end FPLean.Bridge
