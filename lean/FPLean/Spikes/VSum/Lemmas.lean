import ProofLib
import FPLean.Trusted.ISAExt
import FPLean.Spikes.VSum.SpecModel
import FPLean.Spikes.Sum.Lemmas

/-!
# Pure lemmas for the `vsum` spike (untrusted, proved)

Bit-level lane extraction (the forms ProofLib's stepper produces for `faddp s,v.2s` and
`mov s,v.s[i]`, and the lanes `lane32` used by the trusted `execFaddV4S`), the 16-byte chunk loaded
by `ldr q1`, and the model's step equations.
-/

set_option autoImplicit false

namespace FPLean.Spikes.VSum

open AsmCore Arm64 AtomSep FPLean.Spikes.Sum FPLean.Trusted

/-- Lane-packed accumulator, as the vector `FADD` writes it (`r3 ++ r2 ++ r1 ++ r0`). -/
def Acc.toV (a : Acc) : BitVec 128 := a.l3 ++ a.l2 ++ a.l1 ++ a.l0

theorem lane32_append4 (r3 r2 r1 r0 : BitVec 32) :
    lane32 (r3 ++ r2 ++ r1 ++ r0) 0 = r0 ∧ lane32 (r3 ++ r2 ++ r1 ++ r0) 1 = r1 ∧
    lane32 (r3 ++ r2 ++ r1 ++ r0) 2 = r2 ∧ lane32 (r3 ++ r2 ++ r1 ++ r0) 3 = r3 := by
  unfold lane32
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    repeat' split
    all_goals first
      | omega
      | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
      | (simp only [decide_eq_true (by omega : i < _), Bool.true_and]; congr 1; omega)

theorem lane32_toV (a : Acc) :
    lane32 a.toV 0 = a.l0 ∧ lane32 a.toV 1 = a.l1 ∧ lane32 a.toV 2 = a.l2 ∧ lane32 a.toV 3 = a.l3 :=
  lane32_append4 _ _ _ _

/-! ## Lane extraction forms produced by the stepper -/

theorem trunc_trunc_eq_lane0 (v : BitVec 128) :
    BitVec.truncate 32 (BitVec.truncate 64 v) = lane32 v 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane32, hi]
  all_goals omega

theorem extract_trunc_eq_lane1 (v : BitVec 128) :
    BitVec.extractLsb' 32 32 (BitVec.truncate 64 v) = lane32 v 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane32, hi]
  all_goals omega

private theorem mask32 : ((1#128 <<< 32) - 1#128) = BitVec.ofNat 128 (2 ^ 32 - 1) := by decide

theorem trunc_dup20_eq_lane2 (v : BitVec 128) :
    BitVec.truncate 32 (evalSimdDupScalar 20#5 v) = lane32 v 2 := by
  have : evalSimdDupScalar 20#5 v = getSimdLane v 32 2 := by
    simp [evalSimdDupScalar]
  rw [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getSimdLane, mask32]
  simp [lane32, hi]
  intro _
  rw [BitVec.getElem_eq_testBit_toNat, show (4294967295#32).toNat = 2 ^ 32 - 1 from rfl,
    Nat.testBit_two_pow_sub_one]
  simpa using hi

theorem trunc_dup28_eq_lane3 (v : BitVec 128) :
    BitVec.truncate 32 (evalSimdDupScalar 28#5 v) = lane32 v 3 := by
  have : evalSimdDupScalar 28#5 v = getSimdLane v 32 3 := by
    simp [evalSimdDupScalar]
  rw [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getSimdLane, mask32]
  simp [lane32, hi]
  intro _
  rw [BitVec.getElem_eq_testBit_toNat, show (4294967295#32).toNat = 2 ^ 32 - 1 from rfl,
    Nat.testBit_two_pow_sub_one]
  simpa using hi

/-! ## ProofLib's scalar `FADD` forms are `fpAdd` -/

theorem evalFp2Op32_add (a b : BitVec 32) : evalFp2Op32 2#4 a b = (fpAdd fpFormat32 .RNE a b).1 := rfl
theorem evalFp2OpFlags32_add (a b : BitVec 32) :
    evalFp2OpFlags32 2#4 a b = (fpAdd fpFormat32 .RNE a b).2 := rfl
theorem fpAdd32_eq (a b : BitVec 32) : fpAdd32 a b = (fpAdd fpFormat32 .RNE a b).1 := rfl
theorem fpAdd32Flags_eq (a b : BitVec 32) : fpAdd32Flags a b = (fpAdd fpFormat32 .RNE a b).2 := rfl
theorem sumStep_eq (a : BitVec 32 × BitVec 32) (x : BitVec 32) :
    sumStep a x = ((fpAdd fpFormat32 .RNE a.1 x).1, a.2 ||| (fpAdd fpFormat32 .RNE a.1 x).2) := rfl

/-! ## The 16-byte chunk loaded by `ldr q1` -/

theorem lane32_append22 (a b c d : BitVec 32) :
    lane32 ((a ++ b) ++ (c ++ d)) 0 = d ∧ lane32 ((a ++ b) ++ (c ++ d)) 1 = c ∧
    lane32 ((a ++ b) ++ (c ++ d)) 2 = b ∧ lane32 ((a ++ b) ++ (c ++ d)) 3 = a := by
  unfold lane32
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    repeat' split
    all_goals first
      | omega
      | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
      | (simp only [decide_eq_true (by omega : i < _), Bool.true_and]; congr 1; omega)

theorem word32_readSlice (bs : List (BitVec 8)) (off len k : Nat) (h : k + 4 ≤ len) :
    word32OfBytesLE (Pure.readSlice bs off len) k = word32OfBytesLE bs (off + k) := by
  unfold word32OfBytesLE Pure.readSlice
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show k < len by omega, show k + 1 < len by omega, show k + 2 < len by omega,
    show k + 3 < len by omega, ite_true, Nat.add_assoc]

theorem word32_floatBytes (xs : List (BitVec 32)) (i : Nat) (h : i < xs.length) :
    word32OfBytesLE (floatBytes xs) (4 * i) = xs.getD i 0#32 := by
  have e := readSlice_floatBytes xs i h
  rw [word32_readSlice _ _ _ _ (by omega), Nat.add_zero] at e
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem lane32_word128 (bs : List (BitVec 8)) :
    lane32 (word128OfBytesLE bs 0) 0 = word32OfBytesLE bs 0 ∧
    lane32 (word128OfBytesLE bs 0) 1 = word32OfBytesLE bs 4 ∧
    lane32 (word128OfBytesLE bs 0) 2 = word32OfBytesLE bs 8 ∧
    lane32 (word128OfBytesLE bs 0) 3 = word32OfBytesLE bs 12 := by
  unfold word128OfBytesLE word64OfBytesLE
  exact lane32_append22 _ _ _ _

/-- Lane `e` of the chunk loaded from byte offset `16 j` is `xs[4j + e]`. -/
theorem lane32_chunk (xs : List (BitVec 32)) (j : Nat) (h : 4 * j + 4 ≤ xs.length) :
    lane32 (word128OfBytesLE (Pure.readSlice (floatBytes xs) (16 * j) 16) 0) 0 = xs.getD (4 * j) 0#32 ∧
    lane32 (word128OfBytesLE (Pure.readSlice (floatBytes xs) (16 * j) 16) 0) 1 = xs.getD (4 * j + 1) 0#32 ∧
    lane32 (word128OfBytesLE (Pure.readSlice (floatBytes xs) (16 * j) 16) 0) 2 = xs.getD (4 * j + 2) 0#32 ∧
    lane32 (word128OfBytesLE (Pure.readSlice (floatBytes xs) (16 * j) 16) 0) 3 = xs.getD (4 * j + 3) 0#32 := by
  obtain ⟨h0, h1, h2, h3⟩ := lane32_word128 (Pure.readSlice (floatBytes xs) (16 * j) 16)
  rw [h0, h1, h2, h3, word32_readSlice _ _ _ _ (by omega), word32_readSlice _ _ _ _ (by omega),
    word32_readSlice _ _ _ _ (by omega), word32_readSlice _ _ _ _ (by omega),
    show 16 * j + 0 = 4 * (4 * j) by omega, show 16 * j + 4 = 4 * (4 * j + 1) by omega,
    show 16 * j + 8 = 4 * (4 * j + 2) by omega, show 16 * j + 12 = 4 * (4 * j + 3) by omega,
    word32_floatBytes _ _ (by omega), word32_floatBytes _ _ (by omega),
    word32_floatBytes _ _ (by omega), word32_floatBytes _ _ (by omega)]
  exact ⟨rfl, rfl, rfl, rfl⟩

end FPLean.Spikes.VSum
