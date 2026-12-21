import FPLean.Bridge.Proofs.FAdd32Decode

/-!
# R3: bit-level special cases of binary32 `FADD` (`fpAdd fpFormat32 .RNE`, `FPCR = 0`)

NaN propagation per ARM `FPProcessNaNs` (`DN = 0`): first signalling NaN quietened with `IOC`,
else first quiet NaN unchanged; infinities; signed zeros under RNE.
-/

set_option Elab.async false

namespace FPLean.Bridge

open AsmCore Arm64

/-- A signalling NaN as first operand: it is quietened and returned, with `IOC`. -/
theorem fadd32_snan_left (a b : BitVec 32) (ha : IsSNaN32 a) :
    fadd32 a b = (a ||| 0x00400000#32, fpsrIOC) := by
  unfold IsSNaN32 IsNaN32 at ha
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  cases hqa : (frac32 a / 2 ^ 22 % 2 == 0) <;> cases hqb : (frac32 b / 2 ^ 22 % 2 == 0) <;>
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at hqa hqb <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Otherwise a signalling NaN as second operand is quietened and returned, with `IOC`. -/
theorem fadd32_snan_right (a b : BitVec 32) (ha : ¬ IsSNaN32 a) (hb : IsSNaN32 b) :
    fadd32 a b = (b ||| 0x00400000#32, fpsrIOC) := by
  unfold IsSNaN32 IsNaN32 at ha hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  cases hqa : (frac32 a / 2 ^ 22 % 2 == 0) <;> cases hqb : (frac32 b / 2 ^ 22 % 2 == 0) <;>
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at hqa hqb <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- A quiet NaN as first operand (second not signalling) propagates unchanged, no flags. -/
theorem fadd32_qnan_left (a b : BitVec 32) (ha : IsQNaN32 a) (hb : ¬ IsSNaN32 b) :
    fadd32 a b = (a, 0#32) := by
  unfold IsQNaN32 IsNaN32 at ha
  unfold IsSNaN32 IsNaN32 at hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  cases hqa : (frac32 a / 2 ^ 22 % 2 == 0) <;> cases hqb : (frac32 b / 2 ^ 22 % 2 == 0) <;>
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at hqa hqb <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- A quiet NaN as second operand (first not a NaN) propagates unchanged, no flags. -/
theorem fadd32_qnan_right (a b : BitVec 32) (ha : ¬ IsNaN32 a) (hb : IsQNaN32 b) :
    fadd32 a b = (b, 0#32) := by
  unfold IsNaN32 at ha
  unfold IsQNaN32 IsNaN32 at hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  cases hqa : (frac32 a / 2 ^ 22 % 2 == 0) <;> cases hqb : (frac32 b / 2 ^ 22 % 2 == 0) <;>
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at hqa hqb <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- `(±∞) + (±∞)` with equal signs is that infinity, no flags. -/
theorem fadd32_inf_inf_same (a b : BitVec 32) (ha : IsInf32 a) (hb : IsInf32 b)
    (hs : sign32 a = sign32 b) : fadd32 a b = (a, 0#32) := by
  obtain ⟨hea, hfa⟩ := ha; obtain ⟨heb, hfb⟩ := hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  simp only [hea, hfa, heb, hfb, hs, ite_true, beq_self_eq_true, show (255 : ℕ) ≠ 0 by omega]
  rfl

/-- `(+∞) + (-∞)` (either order) is the default NaN `0x7FC00000` with `IOC`. -/
theorem fadd32_inf_inf_opp (a b : BitVec 32) (ha : IsInf32 a) (hb : IsInf32 b)
    (hs : sign32 a ≠ sign32 b) : fadd32 a b = (0x7FC00000#32, fpsrIOC) := by
  obtain ⟨hea, hfa⟩ := ha; obtain ⟨heb, hfb⟩ := hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  have : (sign32 a == sign32 b) = false := by simpa using hs
  simp only [hea, hfa, heb, hfb, this, ite_true, ite_false, Bool.false_eq_true]
  rfl

/-- `±∞ + finite = ±∞`, no flags. -/
theorem fadd32_inf_left (a b : BitVec 32) (ha : IsInf32 a) (hb : IsFinite32 b) :
    fadd32 a b = (a, 0#32) := by
  obtain ⟨hea, hfa⟩ := ha
  unfold IsFinite32 at hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  simp only [hea, hfa, hb, ite_true, ite_false]
  split_ifs <;> rfl

/-- `finite + ±∞ = ±∞`, no flags. -/
theorem fadd32_inf_right (a b : BitVec 32) (ha : IsFinite32 a) (hb : IsInf32 b) :
    fadd32 a b = (b, 0#32) := by
  obtain ⟨heb, hfb⟩ := hb
  unfold IsFinite32 at ha
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  simp only [heb, hfb, ha, ite_true, ite_false]
  split_ifs <;> rfl

/-- Signed zeros under RNE: `±0 + ±0` is `-0` iff both are `-0`, else `+0`; no flags. -/
theorem fadd32_zero_zero (a b : BitVec 32) (ha : IsZero32 a) (hb : IsZero32 b) :
    fadd32 a b = (if sign32 a && sign32 b then 0x80000000#32 else 0x00000000#32, 0#32) := by
  obtain ⟨hea, hfa⟩ := ha; obtain ⟨heb, hfb⟩ := hb
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  simp only [hea, hfa, heb, hfb, and_self, ite_true, ite_false, show (0 : ℕ) ≠ 255 by omega]
  cases sign32 a <;> cases sign32 b <;> rfl

/-- `x + (±0) = x` for finite non-zero `x`, bit-exactly, no flags. -/
theorem fadd32_zero_right (a b : BitVec 32) (ha : IsFinite32 a) (ha0 : ¬ IsZero32 a)
    (hb : IsZero32 b) : fadd32 a b = (a, 0#32) := by
  obtain ⟨heb, hfb⟩ := hb
  unfold IsFinite32 at ha; unfold IsZero32 at ha0
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  simp only [heb, hfb, ha, ha0, and_self, ite_true, ite_false, show (0 : ℕ) ≠ 255 by omega]
  rfl

/-- `(±0) + y = y` for finite non-zero `y`, bit-exactly, no flags. -/
theorem fadd32_zero_left (a b : BitVec 32) (ha : IsZero32 a) (hb : IsFinite32 b)
    (hb0 : ¬ IsZero32 b) : fadd32 a b = (b, 0#32) := by
  obtain ⟨hea, hfa⟩ := ha
  unfold IsFinite32 at hb; unfold IsZero32 at hb0
  unfold fadd32 fpAdd processNaNs2
  rw [unpackFp32 a, unpackFp32 b]
  simp only [hea, hfa, hb, hb0, and_self, ite_true, ite_false, show (0 : ℕ) ≠ 255 by omega]
  rfl

end FPLean.Bridge
