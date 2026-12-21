import FPLean.Bridge.SpecFAdd32
import FPLean.Lemmas.RoundEven

/-!
# binary32 decoding/encoding facts for AlphaProof's `FpFormat` helpers

* `unpackFp32`: `fpFormat32.unpackFp` in terms of the spec fields `sign32`, `exp32`, `frac32`.
* `toReal32_eq_dy`: for finite `x`, `toReal32 x = ±sig32 x · 2^(e32 x)`.
* `pack32_fields`: decoding of `fpFormat32.packNat`.
-/

namespace FPLean.Bridge

open AsmCore Arm64

/-- Significand of a finite pattern as AlphaProof's `unpackFinite` returns it. -/
def sig32 (x : BitVec 32) : ℕ := if exp32 x = 0 then frac32 x else 2 ^ 23 + frac32 x

/-- Exponent of the least significant bit of a finite pattern. -/
def e32 (x : BitVec 32) : ℤ := if exp32 x = 0 then -149 else (exp32 x : ℤ) - 150

theorem fpFormat32_fracBits : fpFormat32.fracBits = 23 := rfl
theorem fpFormat32_expBits : fpFormat32.expBits = 8 := rfl

/-- Sign as a real factor. -/
def sgn (s : Bool) : ℝ := if s then -1 else 1

theorem sgn_mul_sgn (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]

theorem abs_sgn_mul (s : Bool) (r : ℝ) : |sgn s * r| = |r| := by cases s <;> simp [sgn]

theorem nat_and_8388607 (n : ℕ) : n &&& 8388607 = n % 2 ^ 23 :=
  Nat.and_two_pow_sub_one_eq_mod n 23

theorem nat_and_255 (n : ℕ) : n &&& 255 = n % 2 ^ 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 8

theorem nat_8388608_or {y : ℕ} (hy : y < 2 ^ 23) : 8388608 ||| y = 2 ^ 23 + y := by
  have := Nat.two_pow_add_eq_or_of_lt hy 1
  rw [mul_one] at this
  rw [← this]

theorem frac32_lt (x : BitVec 32) : frac32 x < 2 ^ 23 := Nat.mod_lt _ (by norm_num)

theorem exp32_lt (x : BitVec 32) : exp32 x < 2 ^ 8 := Nat.mod_lt _ (by norm_num)

theorem unpackFp32 (x : BitVec 32) :
    fpFormat32.unpackFp x =
      if exp32 x = 255 then
        (if frac32 x = 0 then .inf (sign32 x) else .nan (frac32 x / 2 ^ 22 % 2 == 0))
      else if exp32 x = 0 ∧ frac32 x = 0 then .zero (sign32 x)
      else .finite (sign32 x) (sig32 x) (e32 x) := by
  simp only [FpFormat.unpackFp]
  generalize hN : @BitVec.toNat (FpFormat.width fpFormat32) x = N
  have hN' : @BitVec.toNat 32 x = N := hN
  have hx : N < 2 ^ 32 := hN' ▸ x.isLt
  simp only [exp32, frac32, sign32, sig32, e32, hN']
  simp only [FpFormat.unpackRaw, FpFormat.unpackFinite, fpFormat32,
    FpFormat.maxExp, FpFormat.bias, FpFormat.minExp2]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  norm_num [nat_and_8388607, nat_and_255, Nat.and_one_is_mod]
  have : N / 2147483648 < 2 := by omega
  have hf : N % 8388608 < 2^23 := Nat.mod_lt _ (by norm_num)
  rw [nat_8388608_or hf]
  have hs : N / 2147483648 % 2 = N / 2147483648 := Nat.mod_eq_of_lt this
  have hb : (N / 2147483648 == 1) = decide (N / 2147483648 = 1) := Bool.eq_iff_iff.2 (by simp)
  by_cases h1 : N / 8388608 % 256 = 255 <;> by_cases h2 : N / 8388608 % 256 = 0 <;> simp [h1, h2, hs, hb]
  omega

/-- The real value of a finite pattern is `±sig32 · 2^e32`. -/
theorem toReal32_eq_dy (x : BitVec 32) :
    toReal32 x = sgn (sign32 x) * (sig32 x : ℝ) * (2 : ℝ) ^ (e32 x) := by
  unfold toReal32 sig32 e32 sgn
  by_cases h0 : exp32 x = 0 <;> simp only [h0, ite_true, ite_false] <;> split_ifs <;> push_cast <;> ring

theorem sig32_lt (x : BitVec 32) : sig32 x < 2 ^ 24 := by
  have := frac32_lt x
  unfold sig32; split_ifs <;> omega

theorem e32_ge (x : BitVec 32) : -149 ≤ e32 x := by
  unfold e32; split_ifs with h
  · exact le_refl _
  · omega

theorem e32_le (x : BitVec 32) (h : IsFinite32 x) : e32 x ≤ 104 := by
  have := exp32_lt x
  unfold IsFinite32 at h
  unfold e32; split_ifs <;> omega

/-- Subnormal significands sit at the minimum exponent. -/
theorem sig32_normal (x : BitVec 32) : 2 ^ 23 ≤ sig32 x ∨ e32 x = -149 := by
  unfold sig32 e32; split_ifs <;> simp

theorem sig32_pos (x : BitVec 32) (h : ¬ (exp32 x = 0 ∧ frac32 x = 0)) : 0 < sig32 x := by
  unfold sig32; split_ifs with h0
  · have : frac32 x ≠ 0 := fun hf => h ⟨h0, hf⟩
    omega
  · omega

/-- Finite values are representable: they round to themselves. -/
theorem roundRNE32_toReal32 (x : BitVec 32) : roundRNE32 (toReal32 x) = toReal32 x := by
  rw [toReal32_eq_dy]
  apply roundRNE32_of_repr (n := (if sign32 x then -1 else 1) * (sig32 x : ℤ)) (k := e32 x)
  · cases sign32 x <;> simp [sgn]
  · have := sig32_lt x
    cases sign32 x <;> simp <;> omega
  · exact e32_ge x

set_option maxRecDepth 100000 in
theorem abs_toReal32_lt (x : BitVec 32) (h : IsFinite32 x) : |toReal32 x| < 2 ^ 128 := by
  rw [toReal32_eq_dy, mul_assoc, abs_sgn_mul, abs_of_nonneg (by positivity)]
  have h1 : (sig32 x : ℝ) < 2 ^ 24 := by exact_mod_cast sig32_lt x
  have h2 : (2 : ℝ) ^ (e32 x) ≤ 2 ^ (104 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (e32_le x h)
  have h3 : (0 : ℝ) < 2 ^ (e32 x) := zpow_pos (by norm_num) _
  calc (sig32 x : ℝ) * 2 ^ e32 x < 2 ^ 24 * 2 ^ (104 : ℤ) := by
        exact (mul_lt_mul_of_pos_right h1 h3).trans_le (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = 2 ^ 128 := by
      rw [show (2:ℝ) ^ (104:ℤ) = (2:ℝ) ^ (104:ℕ) from zpow_natCast 2 104, ← pow_add]

/-! ## Packing -/

theorem packNat32 (s : Bool) (be f : ℕ) (hbe : be < 2 ^ 8) (hf : f < 2 ^ 23) :
    fpFormat32.packNat s be f = (if s then 2 ^ 31 else 0) + be * 2 ^ 23 + f := by
  simp only [FpFormat.packNat, fpFormat32, Nat.shiftLeft_eq]
  norm_num only
  have hbe' : be < 256 := by simpa using hbe
  have hf' : f < 8388608 := by simpa using hf
  rw [Nat.mod_eq_of_lt hbe', Nat.mod_eq_of_lt hf']
  have h1 : be * 8388608 ||| f = be * 8388608 + f := by
    rw [show be * 8388608 = 2 ^ 23 * be by ring]; exact (Nat.two_pow_add_eq_or_of_lt hf be).symm
  have h2 : be * 8388608 + f < 2 ^ 31 := by omega
  cases s
  · simp [h1]
  · have := Nat.two_pow_add_eq_or_of_lt h2 1
    simp only [ite_true]
    rw [Nat.or_assoc, h1, show (2147483648 : ℕ) = 2 ^ 31 * 1 by norm_num, ← this]; ring

/-- Fields of a packed pattern. -/
theorem pack32_fields (s : Bool) (be f : ℕ) (hbe : be < 2 ^ 8) (hf : f < 2 ^ 23) :
    sign32 (BitVec.ofNat 32 (fpFormat32.packNat s be f)) = s ∧
    exp32 (BitVec.ofNat 32 (fpFormat32.packNat s be f)) = be ∧
    frac32 (BitVec.ofNat 32 (fpFormat32.packNat s be f)) = f := by
  have hp := packNat32 s be f hbe hf
  have hb : be * 2 ^ 23 ≤ 255 * 2 ^ 23 := Nat.mul_le_mul_right _ (by omega)
  have hlt : fpFormat32.packNat s be f < 2 ^ 32 := by
    rw [hp]; split_ifs <;> omega
  have hx : (BitVec.ofNat 32 (fpFormat32.packNat s be f)).toNat = fpFormat32.packNat s be f := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  unfold sign32 exp32 frac32
  rw [hx, hp]
  refine ⟨?_, ?_, ?_⟩
  · cases s <;> simp <;> omega
  · cases s <;> simp <;> omega
  · cases s <;> simp <;> omega

/-- Real value of a packed finite pattern. -/
theorem toReal32_pack (s : Bool) (be f : ℕ) (hbe : be < 255) (hf : f < 2 ^ 23) :
    toReal32 (BitVec.ofNat 32 (fpFormat32.packNat s be f)) =
      sgn s * (if be = 0 then (f : ℝ) * 2 ^ (-149 : ℤ)
        else ((2 ^ 23 + f : ℕ) : ℝ) * 2 ^ ((be : ℤ) - 150)) := by
  obtain ⟨h1, h2, h3⟩ := pack32_fields s be f (by omega) hf
  unfold toReal32; rw [h1, h2, h3]; rfl

theorem isFinite32_pack (s : Bool) (be f : ℕ) (hbe : be < 255) (hf : f < 2 ^ 23) :
    IsFinite32 (BitVec.ofNat 32 (fpFormat32.packNat s be f)) := by
  obtain ⟨_, h2, _⟩ := pack32_fields s be f (by omega) hf
  unfold IsFinite32; rw [h2]; omega

end FPLean.Bridge
