import FPLean.Bridge.SpecFAdd32
import FPLean.Lemmas.RoundEven
import FPLean.Bridge.Proofs.FAdd32Decode

/-!
# AlphaProof `roundDyadic` (binary32, RNE) equals `roundRNE32`

`rshift_rne`: the guard/round/sticky right shift plus the RNE increment computes `roundEven`.
`roundDyadic32_spec`: the packed result of `roundDyadic fpFormat32 .RNE` decodes to
`±roundRNE32 t` when that is below `2^128`, and is `±∞` with `OFC|IXC` otherwise.
-/

set_option Elab.async false

namespace FPLean.Bridge

open AsmCore Arm64

theorem roundEven_div_of_bracket {y D : ℝ} (hD : 0 < D) {n : ℤ} (h : |y - n * D| < D / 2) :
    roundEven (y / D) = n := by
  apply roundEven_eq_of_abs_lt
  have : y / D - n = (y - n * D) / D := by field_simp
  rw [this, abs_div, abs_of_pos hD, div_lt_iff₀ hD]
  linarith

/-- The right shift with round and sticky bits, followed by the RNE increment, is `roundEven`. -/
theorem rshift_rne (M sig rs : ℕ) (hrs : 1 ≤ rs) (hle : rs ≤ M) (stickyIn sign : Bool) (y : ℝ)
    (hy : if stickyIn then (sig : ℝ) < y ∧ y < sig + 1 else y = sig) :
    ((if fpRoundIncrement sign .RNE ((rshiftWithRoundSticky M sig rs stickyIn).1 &&& 1 != 0)
          (rshiftWithRoundSticky M sig rs stickyIn).2.1 (rshiftWithRoundSticky M sig rs stickyIn).2.2
        then (rshiftWithRoundSticky M sig rs stickyIn).1 + 1
        else (rshiftWithRoundSticky M sig rs stickyIn).1 : ℕ) : ℤ) = roundEven (y / 2 ^ rs) := by
  have hnot : ¬ rs > M := by omega
  simp only [rshiftWithRoundSticky, hnot, ite_false, fpRoundIncrement]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_one_is_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  -- decompose sig = q * 2^rs + b * h + c
  obtain ⟨k, rfl⟩ : ∃ k, rs = k + 1 := ⟨rs - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set h := 2 ^ k with hh
  have hpos : 0 < h := Nat.two_pow_pos k
  have h2 : 2 ^ (k + 1) = 2 * h := by rw [pow_succ]; ring
  set q := sig / 2 ^ (k + 1) with hq
  set b := sig / h % 2 with hbdef
  set c := sig % h with hc
  have hb2 : b < 2 := Nat.mod_lt _ (by norm_num)
  have hch : c < h := Nat.mod_lt _ hpos
  have hdecomp : sig = q * (2 * h) + b * h + c := by
    have e1 := Nat.div_add_mod sig h
    have e2 := Nat.div_add_mod (sig / h) 2
    have e3 : sig / h / 2 = q := by rw [hq, h2, Nat.div_div_eq_div_mul, mul_comm]
    rw [e3] at e2
    nlinarith [e1, e2]
  have hqdiv : q = sig / (2 * h) := by rw [hq, h2]
  -- the real quotient
  have hD : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hD2 : ((2 : ℝ) ^ (k + 1)) = 2 * (h : ℝ) := by rw [hh]; push_cast; ring
  set θ := y - sig with hθ
  have hθ0 : 0 ≤ θ ∧ θ < 1 ∧ (θ = 0 ↔ stickyIn = false) := by
    cases stickyIn <;> simp at hy
    · simp [hθ, hy]
    · refine ⟨by linarith [hy.1], by linarith [hy.2], ?_⟩; simp; linarith [hy.1]
  obtain ⟨hθa, hθb, hθc⟩ := hθ0
  have hyD : y = (q : ℝ) * (2 * h) + b * h + c + θ := by
    have : (sig : ℝ) = (q : ℝ) * (2 * h) + b * h + c := by exact_mod_cast hdecomp
    linarith
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hpos
  have hcR : (c : ℝ) + 1 ≤ h := by exact_mod_cast hch
  interval_cases b
  · -- round bit 0: truncate
    simp only [show ((0 : ℕ) != 0) = false by rfl, Bool.false_and, Bool.false_eq_true, ite_false]
    symm; apply roundEven_div_of_bracket hD
    rw [hD2, abs_lt]; push_cast at hyD ⊢; constructor <;> nlinarith
  · simp only [show ((1 : ℕ) != 0) = true by rfl, Bool.true_and]
    by_cases hs : (c != 0 || stickyIn) = true
    · -- above the half: round up
      simp only [hs, Bool.true_or, ite_true]
      have hpos' : 0 < (c : ℝ) + θ := by
        rcases (Bool.or_eq_true _ _ ▸ hs : _ ∨ _) with h1 | h1
        · have : c ≠ 0 := by simpa using h1
          have : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 this
          linarith
        · have : θ ≠ 0 := fun h0 => by
            have h5 := hθc.1 h0; rw [h5] at h1; exact Bool.false_ne_true h1
          exact lt_of_le_of_ne (by positivity) (fun h0 => this (by
            have : (0 : ℝ) ≤ c := by positivity
            linarith))
      symm; apply roundEven_div_of_bracket hD
      rw [hD2, abs_lt]; push_cast at hyD ⊢; constructor <;> nlinarith
    · -- exact tie
      simp only [Bool.not_eq_true] at hs
      have hc0 : c = 0 := by simp at hs; exact hs.1
      have hst : stickyIn = false := by simp at hs; exact hs.2
      have hθ0 : θ = 0 := hθc.2 hst
      simp only [hs, Bool.false_or]
      simp only [bne_iff_ne, ne_eq] at hs ⊢
      have hy' : y / 2 ^ (k + 1) = (q : ℤ) + 1 / 2 := by
        rw [hD2, hyD, hc0, hθ0]; push_cast; field_simp; ring
      rw [hy', roundEven_tie]
      rcases Nat.even_or_odd q with he | ho
      · have : q % 2 = 0 := Nat.even_iff.1 he
        simp [this, (Int.even_natCast q).2 he]
      · have : q % 2 = 1 := Nat.odd_iff.1 ho
        have h3 : ¬ Even (q : ℤ) := by rw [Int.not_even_iff_odd]; exact (Int.odd_natCast q).2 ho
        simp only [this, h3, ite_false]; simp

end FPLean.Bridge

namespace FPLean.Bridge

open AsmCore Arm64

set_option maxRecDepth 10000 in
/-- **Lemma Rnd.** `roundDyadic fpFormat32 .RNE` on a positive dyadic magnitude `t`
(`t = sig·2^exp2`, or strictly between `sig·2^exp2` and `(sig+1)·2^exp2` when `stickyIn`)
is `±roundRNE32 t` when that is below `2^128`, else `±∞` with `OFC|IXC`. -/
theorem roundDyadic32_spec (sign : Bool) (sig : ℕ) (exp2 : ℤ) (stickyIn : Bool) (t : ℝ)
    (hsig : 0 < sig)
    (ht : if stickyIn then (sig : ℝ) * 2 ^ exp2 < t ∧ t < (sig + 1) * 2 ^ exp2
      else t = sig * 2 ^ exp2)
    (hst : stickyIn = true → 2 ^ 25 ≤ sig ∧ -149 ≤ exp2) :
    (roundRNE32 t < 2 ^ 128 →
      IsFinite32 (BitVec.ofNat 32 (roundDyadic fpFormat32 .RNE sign sig exp2 stickyIn).1) ∧
      toReal32 (BitVec.ofNat 32 (roundDyadic fpFormat32 .RNE sign sig exp2 stickyIn).1) =
        sgn sign * roundRNE32 t) ∧
    (2 ^ 128 ≤ roundRNE32 t →
      roundDyadic fpFormat32 .RNE sign sig exp2 stickyIn =
        (fpFormat32.packInf sign, fpsrOFC ||| fpsrIXC)) := by
  have h0 : (sig == 0) = false := by simp; omega
  simp only [roundDyadic, h0, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [FpFormat.minExp2, FpFormat.maxExp2, FpFormat.bias, FpFormat.maxExp, Nat.shiftLeft_eq,
    fpFormat32_fracBits, fpFormat32_expBits]
  norm_num only [Int.ofNat_eq_natCast, decide_eq_true_eq]
  have hs1 : 2 ^ Nat.log2 sig ≤ sig := Nat.log2_self_le (by omega)
  have hs2 : sig < 2 ^ (Nat.log2 sig + 1) := Nat.lt_log2_self
  generalize Nat.log2 sig = lb at hs1 hs2 ⊢
  generalize hU : (if exp2 + ((lb + 1 : ℕ) : ℤ) - 24 < -149 then (-149 : ℤ)
    else exp2 + ((lb + 1 : ℕ) : ℤ) - 24) = U
  generalize hP : (if exp2 - U ≥ 0 then _ else _ : ℕ × Bool × Bool) = P
  generalize hQ : (if fpRoundIncrement sign .RNE (P.1 &&& 1 != 0) P.2.1 P.2.2 = true
    then P.1 + 1 else P.1) = QR
  -- the real side
  have two0 : (0 : ℝ) < 2 := by norm_num
  have hE : (0 : ℝ) < 2 ^ exp2 := zpow_pos two0 _
  have hUpos : (0 : ℝ) < 2 ^ U := zpow_pos two0 _
  set y := t / 2 ^ exp2 with hydef
  have ht_eq : t = y * 2 ^ exp2 := by rw [hydef]; field_simp
  have hyy : if stickyIn then (sig : ℝ) < y ∧ y < sig + 1 else y = sig := by
    cases stickyIn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ht ⊢
    · rw [hydef, ht]; field_simp
    · constructor
      · rw [hydef, lt_div_iff₀ hE]; exact ht.1
      · rw [hydef, div_lt_iff₀ hE]; exact ht.2
  have hysig : (sig : ℝ) ≤ y ∧ y < sig + 1 := by
    cases stickyIn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hyy
    · rw [hyy]; constructor <;> linarith
    · constructor <;> linarith [hyy.1, hyy.2]
  have hs1R : (2 : ℝ) ^ lb ≤ sig := by exact_mod_cast hs1
  have hs2R : (sig : ℝ) + 1 ≤ 2 ^ (lb + 1) := by exact_mod_cast hs2
  have hz1 : (2 : ℝ) ^ (exp2 + lb) = 2 ^ lb * 2 ^ exp2 := by
    rw [zpow_add₀ two0.ne', zpow_natCast]; ring
  have hz2 : (2 : ℝ) ^ (exp2 + lb + 1) = 2 ^ (lb + 1) * 2 ^ exp2 := by
    rw [show exp2 + lb + 1 = ((lb + 1 : ℕ) : ℤ) + exp2 by push_cast; ring, zpow_add₀ two0.ne',
      zpow_natCast]
  have htlo : (2 : ℝ) ^ (exp2 + lb) ≤ t := by
    rw [hz1, ht_eq]; exact mul_le_mul_of_nonneg_right (hs1R.trans hysig.1) hE.le
  have hthi : t < (2 : ℝ) ^ (exp2 + lb + 1) := by
    rw [hz2, ht_eq]; exact mul_lt_mul_of_pos_right (by linarith [hysig.2]) hE
  have htpos : 0 < t := lt_of_lt_of_le (zpow_pos two0 _) htlo
  have hlog : Int.log 2 t = exp2 + lb := int_log_two_eq htlo hthi
  have hulp : ulpExp32 t = U := by
    unfold ulpExp32; rw [abs_of_pos htpos, hlog, ← hU]; push_cast; split_ifs <;> omega
  have hUge : -149 ≤ U := by rw [← hU]; push_cast; split_ifs <;> omega
  have hUnorm : U ≠ -149 → U = exp2 + lb - 23 := by rw [← hU]; push_cast; split_ifs <;> omega
  have hUge2 : exp2 + lb - 23 ≤ U := by rw [← hU]; push_cast; split_ifs <;> omega
  -- QR is the integer rounding
  have hQR : (QR : ℤ) = roundEven (t / 2 ^ U) := by
    by_cases hsh : exp2 - U ≥ 0
    · have hst' : stickyIn = false := by
        cases stickyIn
        · rfl
        · obtain ⟨h25, he⟩ := hst rfl
          have : 25 ≤ lb := by
            by_contra hc
            have : 2 ^ (lb + 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          exfalso; rw [← hU] at hsh; push_cast at hsh; split_ifs at hsh <;> omega
      subst hst'
      rw [if_pos hsh] at hP
      subst hP
      simp only [fpRoundIncrement, Bool.false_and, Bool.false_eq_true, ite_false] at hQ
      subst hQ
      simp only [Bool.false_eq_true, ite_false] at hyy
      obtain ⟨j, hj⟩ : ∃ j : ℕ, exp2 - U = j := ⟨(exp2 - U).toNat, by omega⟩
      have : t / 2 ^ U = ((sig * 2 ^ j : ℕ) : ℤ) := by
        rw [ht_eq, hyy, show exp2 = U + j by omega, zpow_add₀ two0.ne', zpow_natCast]
        push_cast; field_simp
      rw [this, roundEven_intCast, hj]; simp
    · have hsh' : ¬ (exp2 - U ≥ 0) := hsh
      rw [if_neg hsh'] at hP
      obtain ⟨rs, hrs⟩ : ∃ rs : ℕ, -(exp2 - U) = rs := ⟨(-(exp2 - U)).toNat, by omega⟩
      rw [hrs, Int.toNat_natCast] at hP
      have hdiv : t / 2 ^ U = y / 2 ^ rs := by
        rw [ht_eq, show U = exp2 + rs by omega, zpow_add₀ two0.ne', zpow_natCast]
        field_simp
      rw [hdiv]
      by_cases hle : rs ≤ lb + 1 + 1
      · subst hP
        rw [← hQ]
        exact rshift_rne (lb + 1 + 1) sig rs (by omega) hle stickyIn sign y hyy
      · have : rs > lb + 1 + 1 := by omega
        simp only [rshiftWithRoundSticky, this, ite_true] at hP
        subst hP
        simp only [fpRoundIncrement, Bool.false_and, Bool.false_eq_true, ite_false] at hQ
        subst hQ
        symm
        apply roundEven_eq_of_abs_lt
        have hrsR : (2 : ℝ) ^ (lb + 1) * 4 ≤ 2 ^ rs := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hy0 : 0 ≤ y := le_trans (by positivity) hysig.1
        have hrs0 : (0 : ℝ) < 2 ^ rs := by positivity
        have : y / 2 ^ rs < 1 / 2 := by
          rw [div_lt_iff₀ hrs0]; nlinarith [hysig.2]
        have : 0 ≤ y / 2 ^ rs := div_nonneg hy0 hrs0.le
        rw [abs_lt]; push_cast; constructor <;> linarith
  have hround : roundRNE32 t = (QR : ℝ) * 2 ^ U := by
    unfold roundRNE32; rw [hulp, ← hQR]; push_cast; ring
  have hQRle : QR ≤ 2 ^ 24 := by
    have : t / 2 ^ U < ((2 ^ 24 : ℕ) : ℤ) := by
      rw [div_lt_iff₀ hUpos]
      calc t < (2 : ℝ) ^ (exp2 + lb + 1) := hthi
        _ ≤ 2 ^ ((24 : ℕ) + U) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
        _ = _ := by rw [zpow_add₀ two0.ne', zpow_natCast]; push_cast; ring
    have := roundEven_le_of_lt this
    omega
  have hQRge : U ≠ -149 → 2 ^ 23 ≤ QR := by
    intro hne
    have hUe := hUnorm hne
    have : (((2 ^ 23 : ℕ) : ℤ) : ℝ) ≤ t / 2 ^ U := by
      rw [le_div_iff₀ hUpos]
      calc (((2 ^ 23 : ℕ) : ℤ) : ℝ) * 2 ^ U = 2 ^ ((23 : ℕ) + U) := by
            rw [zpow_add₀ two0.ne', zpow_natCast]; push_cast; ring
        _ = 2 ^ (exp2 + lb) := by congr 1; push_cast; omega
        _ ≤ t := htlo
    have := le_roundEven_of_le this
    omega
  -- packaging
  have p128 : (2 : ℝ) ^ (128 : ℕ) = 340282366920938463463374607431768211456 := by norm_num
  have zp : ∀ n : ℤ, (2 : ℝ) ^ n * 2 = 2 ^ (n + 1) := fun n => by
    rw [zpow_add₀ two0.ne', zpow_one]
  by_cases hbig : QR ≥ 16777216
  · have hQe : QR = 2 ^ 24 := by omega
    have hshr : QR >>> 1 = 8388608 := by rw [hQe]; rfl
    simp only [hbig, ite_true, hshr]
    have hval : roundRNE32 t = 2 ^ ((24 : ℕ) + U) := by
      rw [hround, hQe, zpow_add₀ two0.ne', zpow_natCast]; push_cast; ring
    by_cases hov : U + 1 > 104
    · simp only [hov, ite_true]
      refine ⟨fun h => ?_, fun _ => trivial⟩
      exfalso
      have : (2 : ℝ) ^ (128 : ℕ) ≤ 2 ^ ((24 : ℕ) + U) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      rw [← hval, p128] at this; linarith
    · simp only [hov, ite_false, show ¬ ((8388608 : ℕ) < 8388608) by omega]
      have hbe : (U + 1 - -149 + 1).toNat < 255 := by omega
      refine ⟨fun _ => ⟨isFinite32_pack _ _ _ hbe (by norm_num), ?_⟩, fun h => ?_⟩
      · rw [toReal32_pack _ _ _ hbe (by norm_num),
          if_neg (show ¬ ((U + 1 - -149 + 1).toNat = 0) by omega), hval]
        congr 1
        rw [show ((U + 1 - -149 + 1).toNat : ℤ) - 150 = U + 1 by omega,
          zpow_add₀ two0.ne', zpow_add₀ two0.ne', zpow_natCast]
        push_cast; ring
      · exfalso
        have : (2 : ℝ) ^ ((24 : ℕ) + U) ≤ 2 ^ (127 : ℕ) := by
          rw [← zpow_natCast (n := 127)]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
        rw [← hval] at this; norm_num at this; linarith
  · simp only [hbig, ite_false]
    by_cases hov : U > 104
    · simp only [hov, ite_true]
      refine ⟨fun h => ?_, fun _ => trivial⟩
      exfalso
      have hq := hQRge (by omega)
      have : (2 : ℝ) ^ (128 : ℕ) ≤ roundRNE32 t := by
        rw [hround]
        calc (2 : ℝ) ^ (128 : ℕ) = ((2 ^ 23 : ℕ) : ℝ) * 2 ^ ((105 : ℕ) : ℤ) := by
              rw [zpow_natCast]; push_cast; norm_num
          _ ≤ (QR : ℝ) * 2 ^ U := by
            apply mul_le_mul (by exact_mod_cast hq)
              (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)) (by positivity) (by positivity)
      rw [p128] at this; linarith
    · simp only [hov, ite_false]
      have hQlt : QR < 2 ^ 24 := by omega
      have hlt : roundRNE32 t < 2 ^ (128 : ℕ) := by
        rw [hround]
        calc (QR : ℝ) * 2 ^ U ≤ (QR : ℝ) * 2 ^ ((104 : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega))
                (by positivity)
          _ < ((2 ^ 24 : ℕ) : ℝ) * 2 ^ ((104 : ℕ) : ℤ) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hQlt) (by positivity)
          _ = 2 ^ (128 : ℕ) := by rw [zpow_natCast]; push_cast; norm_num
      rw [p128] at hlt
      refine ⟨fun _ => ?_, fun h => absurd h (not_le.2 hlt)⟩
      by_cases hsub : QR < 8388608
      · simp only [hsub, ite_true]
        have hU149 : U = -149 := by
          by_contra hc; have := hQRge hc; omega
        refine ⟨isFinite32_pack _ _ _ (by norm_num) (by omega), ?_⟩
        rw [toReal32_pack _ _ _ (by norm_num) (by omega), if_pos rfl, hround, hU149]
      · simp only [hsub, ite_false]
        have hbe : (U - -149 + 1).toNat < 255 := by omega
        refine ⟨isFinite32_pack _ _ _ hbe (by omega), ?_⟩
        rw [toReal32_pack _ _ _ hbe (by omega),
          if_neg (show ¬ ((U - -149 + 1).toNat = 0) by omega), hround]
        rw [show ((U - -149 + 1).toNat : ℤ) - 150 = U by omega,
          show 2 ^ 23 + (QR - 8388608) = QR by omega]

end FPLean.Bridge
