import FPLean.Spikes.SumN2.Spec
import FPLean.Spikes.Sum.Lemmas
import FPLean.Spikes.SumUnroll2.Proof

/-! Proof of `SumN2T1` (statement in `FPLean.Spikes.SumN2.Spec`). -/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.SumN2

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Spikes.Sum FPLean.Spikes.SumUnroll2

theorem floatBytes_append (xs ys : List (BitVec 32)) :
    floatBytes (xs ++ ys) = floatBytes xs ++ floatBytes ys := by
  simp [floatBytes, List.flatMap_append]

/-- Split the buffer around the 16 bytes read by one main-loop iteration (`i = 4j`, `o = 4i`).
The middle chunks are addressed exactly as the stepper normalizes the two `ldp` effective
addresses: `x11 - 8` becomes `x + ofNat (o + 8 + (2^64 - 8))` (offset not reduced mod 2^64, which
the symbolic-offset slice reader cannot use), and `x11` becomes `x + ofNat (o + 8)`. -/
theorem split4 (x : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32)) (i o : Nat) (ho : o = 4 * i)
    (h : i + 4 ≤ xs.length) (hb : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo x dq (floatBytes xs) =
      (ptsTo x dq (floatBytes (xs.take i)) ∗
        ptsTo (x + BitVec.ofNat 64 (o + 8 + 18446744073709551608)) dq
          (leBytes32 xs[i] ++ leBytes32 xs[i + 1]) ∗
        ptsTo (x + BitVec.ofNat 64 (o + 8)) dq (leBytes32 xs[i + 2] ++ leBytes32 xs[i + 3]) ∗
        ptsTo (x + BitVec.ofNat 64 (o + 16)) dq (floatBytes (xs.drop (i + 4)))) := by
  subst ho
  have e : xs = xs.take i ++ ([xs[i], xs[i + 1]] ++ ([xs[i + 2], xs[i + 3]] ++ xs.drop (i + 4))) := by
    conv => lhs; rw [← List.take_append_drop i xs]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rfl
  have l1 : (floatBytes (xs.take i)).length = 4 * i := by
    rw [floatBytes_length]; simp; omega
  have l2 : (leBytes32 xs[i] ++ leBytes32 xs[i + 1]).length = 8 := rfl
  have l3 : (leBytes32 xs[i + 2] ++ leBytes32 xs[i + 3]).length = 8 := rfl
  have l4 : (floatBytes (xs.drop (i + 4))).length = 4 * (xs.length - (i + 4)) := by
    rw [floatBytes_length]; simp
  have fe : floatBytes xs = floatBytes (xs.take i) ++ ((leBytes32 xs[i] ++ leBytes32 xs[i + 1]) ++
      ((leBytes32 xs[i + 2] ++ leBytes32 xs[i + 3]) ++ floatBytes (xs.drop (i + 4)))) := by
    conv => lhs; rw [e]
    simp only [floatBytes_append]
    simp [floatBytes, List.flatMap_cons]
  rw [fe, ptsTo_append (bs1 := floatBytes (xs.take i))
      (by simp only [List.length_append, l1, l2, l3, l4]; omega),
    ptsTo_append (bs1 := leBytes32 xs[i] ++ leBytes32 xs[i + 1])
      (by simp only [List.length_append, l2, l3, l4]; omega),
    ptsTo_append (bs1 := leBytes32 xs[i + 2] ++ leBytes32 xs[i + 3]) (by simp only [l3, l4]; omega),
    l1, l2, l3]
  have a1 : x + BitVec.ofNat 64 (4 * i) = x + BitVec.ofNat 64 (4 * i + 8 + 18446744073709551608) := by
    bv_omega
  have a2 : x + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (4 * i + 8) := by
    bv_omega
  have a3 : x + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
      x + BitVec.ofNat 64 (4 * i + 16) := by
    bv_omega
  rw [a3, a2, a1]

theorem sumModel_take_succ4 (xs : List (BitVec 32)) (i : Nat) (h : i + 3 < xs.length) :
    (sumModel (xs.take (i + 4))).zeroExtend 128 =
      BitVec.zeroExtend 128
        (evalFp2Op32 (2#4) (evalFp2Op32 (2#4) (evalFp2Op32 (2#4) (evalFp2Op32 (2#4)
          (sumModel (xs.take i)) xs[i]) xs[i + 1]) xs[i + 2]) xs[i + 3]) := by
  rw [sumModel_take_succ xs (i + 3) h, sumModel_take_succ xs (i + 2) (by omega),
    sumModel_take_succ xs (i + 1) (by omega), sumModel_take_succ xs i (by omega)]; rfl

theorem sumFlags_take_succ4 (xs : List (BitVec 32)) (i : Nat) (h : i + 3 < xs.length) (f : BitVec 32) :
    f ||| sumFlags (xs.take (i + 4)) =
      f ||| sumFlags (xs.take i) ||| evalFp2OpFlags32 (2#4) (sumModel (xs.take i)) xs[i] |||
        evalFp2OpFlags32 (2#4) (evalFp2Op32 (2#4) (sumModel (xs.take i)) xs[i]) xs[i + 1] |||
        evalFp2OpFlags32 (2#4) (evalFp2Op32 (2#4) (evalFp2Op32 (2#4) (sumModel (xs.take i)) xs[i])
          xs[i + 1]) xs[i + 2] |||
        evalFp2OpFlags32 (2#4) (evalFp2Op32 (2#4) (evalFp2Op32 (2#4) (evalFp2Op32 (2#4)
          (sumModel (xs.take i)) xs[i]) xs[i + 1]) xs[i + 2]) xs[i + 3] := by
  rw [sumFlags_take_succ xs (i + 3) h, sumFlags_take_succ xs (i + 2) (by omega),
    sumFlags_take_succ xs (i + 1) (by omega), sumFlags_take_succ xs i (by omega),
    sumModel_take_succ xs (i + 2) (by omega), sumModel_take_succ xs (i + 1) (by omega),
    sumModel_take_succ xs i (by omega)]
  simp only [BitVec.or_assoc]; rfl

/-- `and x8, x1, #3`. -/
theorem and3_eq (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n &&& 3#64 = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  rw [BitVec.toNat_and, h3, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 4 < 2 ^ 64)]
  have := Nat.and_two_pow_sub_one_eq_mod n 2
  simpa using this

/-- `and x10, x1, #~3`. -/
theorem nat_and_not3 (n : Nat) (hn : n < 2 ^ 64) : n &&& 18446744073709551612 = 4 * (n / 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | _ | i
  · simp [Nat.testBit_zero]; omega
  · rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_zero,
      Nat.testBit_zero, Nat.testBit_zero]
    simp; omega
  · rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      Nat.testBit_add_one, Nat.testBit_add_one, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, show 4 * (n / 4) / (2 * 2) = n / 4 by omega,
      show (18446744073709551612 : Nat) / (2 * 2) = 2 ^ 62 - 1 by decide, Nat.testBit_two_pow_sub_one,
      show n / (2 * 2) = n / 4 by omega]
    by_cases h : i < 62
    · simp [h]
    · have h2 : n / 4 < 2 ^ i :=
        Nat.lt_of_lt_of_le (show n / 4 < 2 ^ 62 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
      simp [h, Nat.testBit_lt_two_pow h2]

theorem andnot3_eq (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 18446744073709551612#64 = BitVec.ofNat 64 (4 * (n / 4)) := by
  apply BitVec.eq_of_toNat_eq
  have hc : (18446744073709551612#64 : BitVec 64).toNat = 18446744073709551612 := rfl
  rw [BitVec.toNat_and, hc, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : 4 * (n / 4) < 2 ^ 64)]
  exact nat_and_not3 n hn

/-- Remainder loop at `+0x80` (same shape as the `-O2` loop of `Sum/Proof.lean`, on `x9`/`x8`):
`i` elements consumed, `k + 1` left, `x9 = x + 4i`, `x8 = k + 1`. Exits via `b 0x1c; ret`. -/
theorem rem_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32))
    (x : BitVec 64) (dq : Dfrac) (rb0 : MachineRegs) (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ∀ (k i : Nat) (a8 a9 a10 a11 : BitVec 64) (p : PState) (f : BitVec 32) (s t1 t2 : BitVec 128),
      i + (k + 1) = xs.length →
      a9 = x + BitVec.ofNat 64 (4 * i) → a8 = BitVec.ofNat 64 (k + 1) →
      s = (sumModel (xs.take i)).zeroExtend 128 → f = rb0.fpsr ||| sumFlags (xs.take i) →
      Reaches onExit (pl.atomAddr sumN2Atom.id + 0x80#64)
        (CodeAtomLoaded sumN2Atom pl ∗
          regsOwn { rb0 with x0 := x, x1 := BitVec.ofNat 64 xs.length, x8 := a8, x9 := a9,
                             x10 := a10, x11 := a11, pstate := p, fpsr := f,
                             simd := { rb0.simd with v0 := s, v1 := t1, v2 := t2 } } ∗
          ptsTo x dq (floatBytes xs) ∗ StackBelow rb0.sp 0)
        (sumPost xs x dq rb0) := by
  intro k
  induction k with
  | zero =>
    intro i a8 a9 a10 a11 p f s t1 t2 hlen ha9 ha8 hs hf
    subst ha9 ha8 hs hf
    have hb : 4 * i + 4 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps!
    sym_ret
    have hi : i < xs.length := by omega
    have htake : xs.take (i + 1) = xs := List.take_of_length_le (by omega)
    rw [readSlice_floatBytes xs i hi]
    refine ⟨?_, ?_⟩
    · have e := sumModel_take_succ xs i hi
      rw [htake] at e
      rw [e]; rfl
    · have e := sumFlags_take_succ xs i hi
      rw [htake] at e
      rw [e, BitVec.or_assoc]; rfl
  | succ k ih =>
    intro i a8 a9 a10 a11 p f s t1 t2 hlen ha9 ha8 hs hf
    subst ha9 ha8 hs hf
    have hb : 4 * i + 4 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps!
    have hi : i < xs.length := by omega
    rw [readSlice_floatBytes xs i hi]
    sym_branch hbr
    · refine ih (i + 1) _ _ _ _ _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_
      · rw [show 4 * (i + 1) = 4 * i + 4 by omega]
      · bv_omega
      · rw [sumModel_take_succ xs i hi]; rfl
      · rw [sumFlags_take_succ xs i hi, BitVec.or_assoc]; rfl
    · exfalso
      have hk : k + 1 + 1 < 2 ^ 64 := by rw [floatBytes_length] at hb; omega
      have h1 : BitVec.ofNat 64 (k + 1 + 1) = 1#64 := by simpa using hbr
      have h2 := congrArg BitVec.toNat h1
      simp [Nat.mod_eq_of_lt hk] at h2

/-- Main 4-way loop at `+0x40`: `4j` elements consumed, `r + 1` iterations left (`j + r + 1 = n / 4`),
`x11 = x + 16j + 8`, `x9 = -4j`, `x10 = -4(n/4)`, `x8 = n % 4`. -/
theorem main_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32))
    (x : BitVec 64) (dq : Dfrac) (rb0 : MachineRegs) (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ∀ (r j : Nat) (a8 a9 a10 a11 : BitVec 64) (p : PState) (f : BitVec 32) (s t1 t2 : BitVec 128),
      j + (r + 1) = xs.length / 4 →
      a8 = BitVec.ofNat 64 (xs.length % 4) →
      a9 = 0#64 - BitVec.ofNat 64 (4 * j) → a10 = 0#64 - BitVec.ofNat 64 (4 * (xs.length / 4)) →
      a11 = x + BitVec.ofNat 64 (16 * j) + 8#64 →
      s = (sumModel (xs.take (4 * j))).zeroExtend 128 → f = rb0.fpsr ||| sumFlags (xs.take (4 * j)) →
      Reaches onExit (pl.atomAddr sumN2Atom.id + 0x40#64)
        (CodeAtomLoaded sumN2Atom pl ∗
          regsOwn { rb0 with x0 := x, x1 := BitVec.ofNat 64 xs.length, x8 := a8, x9 := a9,
                             x10 := a10, x11 := a11, pstate := p, fpsr := f,
                             simd := { rb0.simd with v0 := s, v1 := t1, v2 := t2 } } ∗
          ptsTo x dq (floatBytes xs) ∗ StackBelow rb0.sp 0)
        (sumPost xs x dq rb0) := by
  intro r
  induction r with
  | zero =>
    intro j a8 a9 a10 a11 p f s t1 t2 hm ha8 ha9 ha10 ha11 hs hf
    subst ha8 ha9 ha10 ha11 hs hf
    have hb : 4 * (4 * j) + 16 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sep_rw [split4 x dq xs (4 * j) (16 * j) (by omega) (by omega) (by omega)]
    sym_steps!
    sep_rw [← split4 x dq xs (4 * j) (16 * j) (by omega) (by omega) (by omega)]
    have h3 : 4 * j + 3 < xs.length := by omega
    have heq : 0#64 - BitVec.ofNat 64 (4 * (xs.length / 4)) = 0#64 - BitVec.ofNat 64 (4 * j) - 4#64 := by
      bv_omega
    sym_branch hbr
    · simp [heq] at hbr
    · sym_steps
      sym_branch hbr2
      · -- n % 4 = 0: return
        have hmod : xs.length % 4 = 0 := by
          have := congrArg BitVec.toNat (beq_iff_eq.mp hbr2)
          simpa [Nat.mod_eq_of_lt (show xs.length % 4 < 2 ^ 64 by omega)] using this
        have htake : xs.take (4 * j + 4) = xs := List.take_of_length_le (by omega)
        sym_steps
        sym_ret
        refine ⟨?_, ?_⟩
        · have e := sumModel_take_succ4 xs (4 * j) h3
          rw [htake] at e
          exact e.symm
        · have e := sumFlags_take_succ4 xs (4 * j) h3 rb0.fpsr
          rw [htake] at e
          exact e.symm
      · -- n % 4 ≠ 0: remainder loop
        have hmod : xs.length % 4 ≠ 0 := by
          intro h0; rw [h0] at hbr2; simp at hbr2
        sym_steps to 0x80
        obtain ⟨k, hk⟩ : ∃ k, xs.length % 4 = k + 1 := ⟨xs.length % 4 - 1, by omega⟩
        refine rem_loop onExit pl xs x dq rb0 hbnd k (4 * j + 4) _ _ _ _ _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_
        · bv_omega
        · rw [hk]
        · exact (sumModel_take_succ4 xs (4 * j) h3).symm
        · exact (sumFlags_take_succ4 xs (4 * j) h3 rb0.fpsr).symm
  | succ r ih =>
    intro j a8 a9 a10 a11 p f s t1 t2 hm ha8 ha9 ha10 ha11 hs hf
    subst ha8 ha9 ha10 ha11 hs hf
    have hb : 4 * (4 * j) + 16 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sep_rw [split4 x dq xs (4 * j) (16 * j) (by omega) (by omega) (by omega)]
    sym_steps!
    sep_rw [← split4 x dq xs (4 * j) (16 * j) (by omega) (by omega) (by omega)]
    have h3 : 4 * j + 3 < xs.length := by omega
    have hne : 0#64 - BitVec.ofNat 64 (4 * (xs.length / 4)) ≠ 0#64 - BitVec.ofNat 64 (4 * j) - 4#64 := by
      bv_omega
    sym_branch hbr
    · refine ih (j + 1) _ _ _ _ _ _ _ _ _ (by omega) rfl ?_ rfl ?_ ?_ ?_
      · bv_omega
      · bv_omega
      · rw [show 4 * (j + 1) = 4 * j + 4 by omega]
        exact (sumModel_take_succ4 xs (4 * j) h3).symm
      · rw [show 4 * (j + 1) = 4 * j + 4 by omega]
        exact (sumFlags_take_succ4 xs (4 * j) h3 rb0.fpsr).symm
    · exact absurd (beq_iff_eq.mp (by simpa using hbr)) hne

theorem sumN2_T1 : SumN2T1 := by
  intro onExit pl xs x dq
  sym_open_inv as ⟨hx0, hx1, hbnd⟩
  have hn : xs.length < 2 ^ 64 := by omega
  sym_branch hbr
  · rw [hx1] at hbr
    have h1 : BitVec.ofNat 64 xs.length = 0#64 := by simpa using hbr
    have h2 := congrArg BitVec.toNat h1
    simp [Nat.mod_eq_of_lt hn] at h2
    subst h2
    sym_steps
    sym_ret
    exact ⟨rfl, by simp [sumFlags]⟩
  · rw [hx0, hx1]
    rw [hx1] at hbr
    sym_steps
    rw [sepConj_comm (StackBelow rb0.sp 0) (ptsTo x dq (floatBytes xs)), and3_eq _ hn]
    have h0 : xs.length ≠ 0 := by intro h; simp [h] at hbr
    sym_branch hbr1
    · -- n ≥ 4: main loop
      have h4 : 4 ≤ xs.length := by
        have := of_decide_eq_true hbr1
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
        simpa using this
      sym_steps to 0x40
      rw [andnot3_eq _ hn]
      obtain ⟨r, hr⟩ : ∃ r, xs.length / 4 = 0 + (r + 1) := ⟨xs.length / 4 - 1, by omega⟩
      exact main_loop onExit pl xs x dq rb0 hbnd r 0 _ _ _ _ _ _ _ _ _ (by omega) rfl (by simp)
        (by simp) (by simp) rfl (by simp [sumFlags])
    · -- 1 ≤ n < 4: remainder loop only
      have h4 : xs.length < 4 := by
        have := of_decide_eq_false hbr1
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
        simp at this; omega
      sym_steps
      sym_branch hbr2
      · sym_steps to 0x80
        obtain ⟨k, hk⟩ : ∃ k, xs.length = 0 + (k + 1) := ⟨xs.length - 1, by omega⟩
        exact rem_loop onExit pl xs x dq rb0 hbnd k 0 _ _ _ _ _ _ _ _ _ (by omega) (by bv_omega)
          (by rw [Nat.mod_eq_of_lt h4]; congr 1; omega) rfl (by simp [sumFlags])
      · exfalso
        have := congrArg BitVec.toNat (beq_iff_eq.mp (by simpa using hbr2))
        simp [Nat.mod_eq_of_lt (show xs.length % 4 < 2 ^ 64 by omega)] at this
        omega

end FPLean.Spikes.SumN2
