import FPLean.Spikes.SumUnroll2.Spec
import FPLean.Spikes.Sum.Lemmas

/-! Proof of `SumUnroll2T1` (statement in `FPLean.Spikes.SumUnroll2.Spec`). -/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.SumUnroll2

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Spikes.Sum

/-- The `ldp s1, s2` 8-byte read, split into two 4-byte words. -/
theorem word32_readSlice8 (bs : List (BitVec 8)) (off k : Nat) (hk : k ≤ 4) :
    word32OfBytesLE (Pure.readSlice bs off 8) k = word32OfBytesLE (Pure.readSlice bs (off + k) 4) 0 := by
  simp only [word32OfBytesLE, Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take,
    List.getElem?_drop]
  simp [show k + 3 < 8 by omega, show k + 2 < 8 by omega, show k + 1 < 8 by omega,
    show k < 8 by omega, Nat.add_assoc]

theorem shl2_toNat (i : Nat) (h : 4 * i < 2 ^ 64) :
    (BitVec.ofNat 64 i <<< 2).toNat = 4 * i := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem sumModel_take_succ2 (xs : List (BitVec 32)) (i : Nat) (h : i + 1 < xs.length) :
    (sumModel (xs.take (i + 2))).zeroExtend 128 =
      BitVec.zeroExtend 128
        (evalFp2Op32 (2#4) (evalFp2Op32 (2#4) (sumModel (xs.take i)) xs[i]) xs[i + 1]) := by
  rw [sumModel_take_succ xs (i + 1) h, sumModel_take_succ xs i (by omega)]; rfl

theorem sumFlags_take_succ2 (xs : List (BitVec 32)) (i : Nat) (h : i + 1 < xs.length) (f : BitVec 32) :
    f ||| sumFlags (xs.take (i + 2)) =
      f ||| sumFlags (xs.take i) ||| evalFp2OpFlags32 (2#4) (sumModel (xs.take i)) xs[i] |||
        evalFp2OpFlags32 (2#4) (evalFp2Op32 (2#4) (sumModel (xs.take i)) xs[i]) xs[i + 1] := by
  rw [sumFlags_take_succ xs (i + 1) h, sumFlags_take_succ xs i (by omega),
    sumModel_take_succ xs i (by omega)]
  simp only [BitVec.or_assoc]; rfl

theorem getLsbD_ofNat_zero (n : Nat) : (BitVec.ofNat 64 n).getLsbD 0 = decide (n % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp

/-- `and x9, x1, #~1` on `x1 = n`. -/
theorem nat_and_not1 (n : Nat) (hn : n < 2 ^ 64) : n &&& 18446744073709551614 = 2 * (n / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · simp [Nat.testBit_zero]
  · rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show 2 * (n / 2) / 2 = n / 2 by omega,
      show (18446744073709551614 : Nat) / 2 = 2 ^ 63 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 63
    · simp [h]
    · have h2 : n / 2 < 2 ^ i :=
        Nat.lt_of_lt_of_le (show n / 2 < 2 ^ 63 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
      simp [h, Nat.testBit_lt_two_pow h2]

theorem and_not1_toNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 18446744073709551614#64).toNat = 2 * (n / 2) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact nat_and_not1 n hn

/-- Odd tail at `+0x4c`: one element left (`i + 1 = n`), `x8 = i`. -/
theorem sum2_tail (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32))
    (x : BitVec 64) (dq : Dfrac) (rb0 : MachineRegs) (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64)
    (i : Nat) (a1 a8 a9 a10 : BitVec 64) (p : PState) (f : BitVec 32) (s t1 t2 : BitVec 128)
    (hi : i + 1 = xs.length) (ha8 : a8 = BitVec.ofNat 64 i)
    (hs : s = (sumModel (xs.take i)).zeroExtend 128)
    (hf : f = rb0.fpsr ||| sumFlags (xs.take i)) :
    Reaches onExit (pl.atomAddr sumUnroll2Atom.id + 0x4c#64)
      (CodeAtomLoaded sumUnroll2Atom pl ∗
        regsOwn { rb0 with x0 := x, x1 := a1, x8 := a8, x9 := a9,
                           x10 := a10, pstate := p, fpsr := f,
                           simd := { rb0.simd with v0 := s, v1 := t1, v2 := t2 } } ∗
        ptsTo x dq (floatBytes xs) ∗ StackBelow rb0.sp 0)
      (sumPost xs x dq rb0) := by
  subst ha8 hs hf
  have hsh := shl2_toNat i (by omega)
  have hb : (BitVec.ofNat 64 i <<< 2).toNat + 4 ≤ (floatBytes xs).length := by
    rw [floatBytes_length, hsh]; omega
  sym_steps!
  have hi' : i < xs.length := by omega
  have htake : xs.take (i + 1) = xs := List.take_of_length_le (by omega)
  rw [hsh, readSlice_floatBytes xs i hi']
  sym_ret
  refine ⟨?_, ?_⟩
  · have e := sumModel_take_succ xs i hi'
    rw [htake] at e
    rw [e]; rfl
  · have e := sumFlags_take_succ xs i hi'
    rw [htake] at e
    rw [e, BitVec.or_assoc]; rfl

theorem sum2_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32))
    (x : BitVec 64) (dq : Dfrac) (rb0 : MachineRegs) (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ∀ (r j : Nat) (a8 a9 a10 : BitVec 64) (p : PState) (f : BitVec 32) (s t1 t2 : BitVec 128),
      2 * (j + (r + 1)) ≤ xs.length → xs.length ≤ 2 * (j + (r + 1)) + 1 → a9.toNat = 2 * (j + (r + 1)) →
      a8 = BitVec.ofNat 64 (2 * j) →
      s = (sumModel (xs.take (2 * j))).zeroExtend 128 →
      f = rb0.fpsr ||| sumFlags (xs.take (2 * j)) →
      Reaches onExit (pl.atomAddr sumUnroll2Atom.id + 0x2c#64)
        (CodeAtomLoaded sumUnroll2Atom pl ∗
          regsOwn { rb0 with x0 := x, x1 := BitVec.ofNat 64 xs.length, x8 := a8, x9 := a9,
                             x10 := a10, pstate := p, fpsr := f,
                             simd := { rb0.simd with v0 := s, v1 := t1, v2 := t2 } } ∗
          ptsTo x dq (floatBytes xs) ∗ StackBelow rb0.sp 0)
        (sumPost xs x dq rb0) := by
  intro r
  induction r with
  | zero =>
    intro j a8 a9 a10 p f s t1 t2 hm hm2 ha9 ha8 hs hf
    subst ha8 hs hf
    have hb : 4 * (2 * j) + 8 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    have hsh := shl2_toNat (2 * j) (by omega)
    have hb' : (BitVec.ofNat 64 (2 * j) <<< 2).toNat + 8 ≤ (floatBytes xs).length := by
      rw [hsh]; omega
    sym_steps!
    have hi0 : 2 * j < xs.length := by omega
    have hi1 : 2 * j + 1 < xs.length := by omega
    rw [hsh, word32_readSlice8 _ _ 0 (by omega), word32_readSlice8 _ _ 4 (by omega), Nat.add_zero,
      show 4 * (2 * j) + 4 = 4 * (2 * j + 1) by omega, readSlice_floatBytes xs _ hi0,
      readSlice_floatBytes xs _ hi1]
    have ha9' : a9 = BitVec.ofNat 64 (2 * j) + 2#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [ha9, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * j < 2 ^ 64)]
      simp; omega
    sym_branch hbr
    · simp [ha9'] at hbr
    · sym_branch hbr2
      · -- even length: return
        rw [getLsbD_ofNat_zero] at hbr2
        have hlen : xs.length = 2 * j + 2 := by simp at hbr2; omega
        have htake : xs.take (2 * j + 2) = xs := List.take_of_length_le (by omega)
        sym_ret
        refine ⟨?_, ?_⟩
        · have e := sumModel_take_succ2 xs (2 * j) hi1
          rw [htake] at e
          exact e.symm
        · have e := sumFlags_take_succ2 xs (2 * j) hi1 rb0.fpsr
          rw [htake] at e
          exact e.symm
      · -- odd length: one more element
        rw [getLsbD_ofNat_zero] at hbr2
        have hodd : 2 * j + 2 + 1 = xs.length := by simp at hbr2; omega
        refine sum2_tail onExit pl xs x dq rb0 hbnd (2 * j + 2) _ _ _ _ _ _ _ _ _ hodd ?_ ?_ ?_
        · apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]
        · rw [sumModel_take_succ2 xs (2 * j) hi1]
        · rw [sumFlags_take_succ2 xs (2 * j) hi1]
  | succ r ih =>
    intro j a8 a9 a10 p f s t1 t2 hm hm2 ha9 ha8 hs hf
    subst ha8 hs hf
    have hsh := shl2_toNat (2 * j) (by omega)
    have hb' : (BitVec.ofNat 64 (2 * j) <<< 2).toNat + 8 ≤ (floatBytes xs).length := by
      rw [hsh, floatBytes_length]; omega
    sym_steps!
    have hi0 : 2 * j < xs.length := by omega
    have hi1 : 2 * j + 1 < xs.length := by omega
    rw [hsh, word32_readSlice8 _ _ 0 (by omega), word32_readSlice8 _ _ 4 (by omega), Nat.add_zero,
      show 4 * (2 * j) + 4 = 4 * (2 * j + 1) by omega, readSlice_floatBytes xs _ hi0,
      readSlice_floatBytes xs _ hi1]
    have hne : a9 ≠ BitVec.ofNat 64 (2 * j) + 2#64 := by
      intro h
      have h2 := congrArg BitVec.toNat h
      rw [ha9, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * j < 2 ^ 64)] at h2
      simp at h2; omega
    sym_branch hbr
    · refine ih (j + 1) _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [ha9]; omega) ?_ ?_ ?_
      · apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      · rw [show 2 * (j + 1) = 2 * j + 2 by omega, sumModel_take_succ2 xs (2 * j) hi1]
      · rw [show 2 * (j + 1) = 2 * j + 2 by omega, sumFlags_take_succ2 xs (2 * j) hi1]
    · simp [hne] at hbr

theorem sumUnroll2_T1 : SumUnroll2T1 := by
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
    rw [sepConj_comm (StackBelow rb0.sp 0) (ptsTo x dq (floatBytes xs))]
    sym_branch hbr1
    · -- n ≥ 2: set up the unrolled loop
      sym_steps to 0x2c
      have h0 : xs.length ≠ 0 := by intro h; simp [h] at hbr
      have h1 : xs.length ≠ 1 := by intro h; simp [h] at hbr1
      obtain ⟨r, hr⟩ : ∃ r, xs.length / 2 = 0 + (r + 1) := ⟨xs.length / 2 - 1, by omega⟩
      exact sum2_loop onExit pl xs x dq rb0 hbnd r 0 _ _ _ _ _ _ _ _ (by omega) (by omega)
        (by rw [and_not1_toNat _ hn]; omega) rfl rfl (by simp [sumFlags])
    · -- n = 1: straight to the odd tail
      sym_steps to 0x4c
      have h1 : xs.length = 1 := by
        have h2 : BitVec.ofNat 64 xs.length = 1#64 := by simpa using hbr1
        have h3 := congrArg BitVec.toNat h2
        simpa [Nat.mod_eq_of_lt hn] using h3
      exact sum2_tail onExit pl xs x dq rb0 hbnd 0 _ _ _ _ _ _ _ _ _ (by omega) rfl rfl
        (by simp [sumFlags])

end FPLean.Spikes.SumUnroll2
