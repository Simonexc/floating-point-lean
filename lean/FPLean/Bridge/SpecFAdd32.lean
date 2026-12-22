-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Log
import Arm64.Trusted.ISA.Float

/-!
# Bridge spec: binary32 `FADD` (AlphaProof `fpAdd fpFormat32 .RNE`) versus real rounding

Independent, deliberately simple definitions over `ℝ`:

* `toReal32` decodes a finite binary32 bit pattern to the real number it denotes;
* `roundRNE32` rounds a real number to nearest, ties to even, with the binary32 exponent range
  (gradual underflow; unbounded above: overflow is decided separately by `|roundRNE32 r| < 2^128`,
  which is IEEE 754 §7.4 for round-to-nearest);
* `F32` is the set of finite binary32 values, `m · 2^k` with `|m| < 2^24`, `-149 ≤ k ≤ 104`.

The statements below are the proposed bridge contract (proofs live in `Bridge/Proofs/FAdd32*.lean`).
`fpAdd` is AlphaProof Code's model, `FPCR = 0` (RNE, `FZ = 0`, `DN = 0`).
-/

namespace FPLean.Bridge

open AsmCore Arm64

/-! ## Bit fields and decoding -/

/-- Sign bit (bit 31). -/
def sign32 (x : BitVec 32) : Bool := x.toNat / 2 ^ 31 = 1

/-- Biased exponent field (bits 30..23). -/
def exp32 (x : BitVec 32) : ℕ := x.toNat / 2 ^ 23 % 2 ^ 8

/-- Fraction field (bits 22..0). -/
def frac32 (x : BitVec 32) : ℕ := x.toNat % 2 ^ 23

/-- Finite (zero, subnormal or normal): exponent field not all ones. -/
def IsFinite32 (x : BitVec 32) : Prop := exp32 x ≠ 255

instance (x : BitVec 32) : Decidable (IsFinite32 x) := inferInstanceAs (Decidable (_ ≠ _))

/-- `±0`. -/
def IsZero32 (x : BitVec 32) : Prop := exp32 x = 0 ∧ frac32 x = 0

/-- `±∞`. -/
def IsInf32 (x : BitVec 32) : Prop := exp32 x = 255 ∧ frac32 x = 0

/-- NaN (exponent all ones, non-zero fraction). -/
def IsNaN32 (x : BitVec 32) : Prop := exp32 x = 255 ∧ frac32 x ≠ 0

/-- Signalling NaN: quiet bit (bit 22) clear. -/
def IsSNaN32 (x : BitVec 32) : Prop := IsNaN32 x ∧ frac32 x / 2 ^ 22 % 2 = 0

/-- Quiet NaN: quiet bit (bit 22) set. -/
def IsQNaN32 (x : BitVec 32) : Prop := IsNaN32 x ∧ frac32 x / 2 ^ 22 % 2 = 1

/-- The real value of a finite binary32 pattern:
`(-1)^s · f · 2^-149` (exponent field 0), else `(-1)^s · (2^23 + f) · 2^(e - 150)`.
(Meaningless for `exp32 x = 255`.) -/
noncomputable def toReal32 (x : BitVec 32) : ℝ :=
  (if sign32 x then -1 else 1) *
    (if exp32 x = 0 then (frac32 x : ℝ) * (2 : ℝ) ^ (-149 : ℤ)
     else ((2 ^ 23 + frac32 x : ℕ) : ℝ) * (2 : ℝ) ^ ((exp32 x : ℤ) - 150))

/-! ## Rounding over ℝ -/

/-- Round a real to the nearest integer, ties to the even integer. -/
noncomputable def roundEven (x : ℝ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
  else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

/-- binary32 quantum exponent of `r` (precision 24, minimum quantum `2^-149`, no upper bound):
`max (⌊log₂ |r|⌋ - 23) (-149)`. -/
noncomputable def ulpExp32 (r : ℝ) : ℤ := max (Int.log 2 |r| - 23) (-149)

/-- Round to nearest, ties to even, binary32 precision and gradual underflow, unbounded exponent
above. The binary32 result is this value when `|roundRNE32 r| < 2^128`, and `±∞` otherwise. -/
noncomputable def roundRNE32 (r : ℝ) : ℝ :=
  (roundEven (r / (2 : ℝ) ^ ulpExp32 r) : ℝ) * (2 : ℝ) ^ ulpExp32 r

/-- The finite binary32 values. -/
def F32 : Set ℝ :=
  {y | ∃ m k : ℤ, |m| < 2 ^ 24 ∧ -149 ≤ k ∧ k ≤ 104 ∧ y = (m : ℝ) * (2 : ℝ) ^ k}

/-- `y` is a finite binary32 value whose canonical significand is even (canonical: normal,
`2^23 ≤ |m|`, or minimal exponent `k = -149`). Used for the tie rule. -/
def EvenF32 (y : ℝ) : Prop :=
  ∃ m k : ℤ, |m| < 2 ^ 24 ∧ -149 ≤ k ∧ k ≤ 104 ∧ (2 ^ 23 ≤ |m| ∨ k = -149) ∧ Even m ∧
    y = (m : ℝ) * (2 : ℝ) ^ k

/-- Results of `fpAdd` on binary32. -/
def fadd32 (a b : BitVec 32) : BitVec 32 × BitVec 32 := fpAdd fpFormat32 .RNE a b

/-! ## Proposed statements (proved in `Bridge/Proofs/FAdd32*.lean`, `Lemmas/RoundRNE32Props.lean`)

Each statement is a `Prop`; its proof is a theorem `<name>_holds` elsewhere. -/

/-- Spec sanity: below the overflow threshold `roundRNE32 r` is a finite binary32 value and no
finite binary32 value is nearer to `r`. -/
def RoundRNE32_Nearest : Prop :=
  ∀ r : ℝ, |r| < 2 ^ 128 - 2 ^ 103 →
    roundRNE32 r ∈ F32 ∧ ∀ z ∈ F32, |r - roundRNE32 r| ≤ |r - z|

/-- Spec sanity: on a tie (another finite binary32 value equally near), `roundRNE32 r` has an
even canonical significand. -/
def RoundRNE32_TieEven : Prop :=
  ∀ r : ℝ, |r| < 2 ^ 128 - 2 ^ 103 → ∀ z ∈ F32, z ≠ roundRNE32 r →
    |r - z| = |r - roundRNE32 r| → EvenF32 (roundRNE32 r)

/-- Overflow threshold of RNE: `2^128 (1 - 2^-25)`. -/
def RoundRNE32_Threshold : Prop :=
  ∀ r : ℝ, |roundRNE32 r| < 2 ^ 128 ↔ |r| < 2 ^ 128 - 2 ^ 103

/-- **R1.** Finite operands, no overflow: the result is finite and is the RNE rounding of the
exact real sum. -/
def FAdd32_R1 : Prop :=
  ∀ a b : BitVec 32, IsFinite32 a → IsFinite32 b →
    |toReal32 a + toReal32 b| < 2 ^ 128 - 2 ^ 103 →
    IsFinite32 (fadd32 a b).1 ∧ toReal32 (fadd32 a b).1 = roundRNE32 (toReal32 a + toReal32 b)

/-- **R1-overflow.** Finite operands, overflow: the infinity with the sign of the exact sum,
flags `OFC | IXC`. -/
def FAdd32_Overflow : Prop :=
  ∀ a b : BitVec 32, IsFinite32 a → IsFinite32 b →
    2 ^ 128 - 2 ^ 103 ≤ |toReal32 a + toReal32 b| →
    fadd32 a b = (if toReal32 a + toReal32 b < 0 then 0xFF800000#32 else 0x7F800000#32,
      fpsrOFC ||| fpsrIXC)

/-- **R1-iff.** For finite operands: finite result iff no overflow (stated over ℝ). -/
def FAdd32_FiniteIff : Prop :=
  ∀ a b : BitVec 32, IsFinite32 a → IsFinite32 b →
    (IsFinite32 (fadd32 a b).1 ↔ |toReal32 a + toReal32 b| < 2 ^ 128 - 2 ^ 103)

/-- **R2.** Standard model without absolute term (gradual underflow makes subnormal sums exact). -/
def FAdd32_RelError : Prop :=
  ∀ a b : BitVec 32, IsFinite32 a → IsFinite32 b → IsFinite32 (fadd32 a b).1 →
    ∃ δ : ℝ, |δ| ≤ (2 : ℝ) ^ (-24 : ℤ) ∧
      toReal32 (fadd32 a b).1 = (toReal32 a + toReal32 b) * (1 + δ)

/-- **R3.** Bit-level special cases (NaN propagation per `FPProcessNaNs`, `DN = 0`; infinities;
signed zeros under RNE; `x + ±0 = ±0 + x = x` for **finite nonzero** `x`: not for `x = ±0`, which
the zero clause covers, nor for NaN or ∞). -/
def FAdd32_Special : Prop :=
  (∀ a b : BitVec 32, IsSNaN32 a → fadd32 a b = (a ||| 0x00400000#32, fpsrIOC)) ∧
  (∀ a b : BitVec 32, ¬ IsSNaN32 a → IsSNaN32 b → fadd32 a b = (b ||| 0x00400000#32, fpsrIOC)) ∧
  (∀ a b : BitVec 32, IsQNaN32 a → ¬ IsSNaN32 b → fadd32 a b = (a, 0#32)) ∧
  (∀ a b : BitVec 32, ¬ IsNaN32 a → IsQNaN32 b → fadd32 a b = (b, 0#32)) ∧
  (∀ a b : BitVec 32, IsInf32 a → IsInf32 b → sign32 a = sign32 b → fadd32 a b = (a, 0#32)) ∧
  (∀ a b : BitVec 32, IsInf32 a → IsInf32 b → sign32 a ≠ sign32 b →
    fadd32 a b = (0x7FC00000#32, fpsrIOC)) ∧
  (∀ a b : BitVec 32, IsInf32 a → IsFinite32 b → fadd32 a b = (a, 0#32)) ∧
  (∀ a b : BitVec 32, IsFinite32 a → IsInf32 b → fadd32 a b = (b, 0#32)) ∧
  (∀ a b : BitVec 32, IsZero32 a → IsZero32 b →
    fadd32 a b = (if sign32 a && sign32 b then 0x80000000#32 else 0x00000000#32, 0#32)) ∧
  (∀ a b : BitVec 32, IsFinite32 a → ¬ IsZero32 a → IsZero32 b → fadd32 a b = (a, 0#32)) ∧
  (∀ a b : BitVec 32, IsZero32 a → IsFinite32 b → ¬ IsZero32 b → fadd32 a b = (b, 0#32))

end FPLean.Bridge
