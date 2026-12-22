import FPLean.Kernels.TorchSum.SpecV2_1
import FPLean.Kernels.TorchSum.Proofs.SpecialV2
import FPLean.Kernels.TorchSum.StatementInputs
import FPLean.Kernels.TorchSum.SpecV2_2Binary
import FPLean.Kernels.TorchSum.SpecV2Superseded
import FPLean.Kernels.TorchSum.SpecV2_2Examples

/-!
# Lemmas for draft contract v2.1: no `UFC`, `+0` for signed-zero sums, the sign of `∞` by sign

* `fpAdd32_noUFC`: AlphaProof Code's `fpAdd fpFormat32 .RNE` never sets `UFC`, for every operand
  pair. With `fpAdd_flags_just` (v2) this gives flags within `IOC | OFC | IXC`
  (`justFlagsV2_1_of_fpAdd`, `accFlags_justV2_1`).
* `SumTree.posZ`, `eval_posZ`: a tree that contains at least one `+0` constant node evaluates to
  `+0` on signed-zero inputs; `innerTree_posZ`: every inner tree of the NEON family is such a tree.
* `SameSide`, `eval_sameSide`: if every leaf is `inf` (sign `s`) or finite on the side of `0` given by
  `s` (`≥ 0` for `+∞`, `≤ 0` for `-∞`), so is the value of every tree.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge AsmCore Arm64

/-! ## `UFC` is never set by binary32 addition -/


theorem log2_ge_23 {sig : ℕ} (h : 2 ^ 23 ≤ sig) : 23 ≤ sig.log2 := by
  rw [Nat.le_log2 (by omega)]; exact h

/-- `roundDyadic` on binary32 never sets `UFC` when the exponent is at least `-149` and either the
sticky input is clear (the value is exact on the `2^-149` grid) or the significand has at least 24
bits (the value is not tiny). -/
theorem roundDyadic32_noUFC (rm : FpRoundMode) (s : Bool) (sig : ℕ) (e : ℤ) (st : Bool)
    (he : -149 ≤ e) (hst : st = false ∨ 2 ^ 23 ≤ sig) :
    NoUFC (roundDyadic fpFormat32 rm s sig e st).2 := by
  unfold roundDyadic
  split
  · show NoUFC 0#32; unfold NoUFC; decide
  have hmin : fpFormat32.minExp2 = -149 := by decide
  have hfb : fpFormat32.fracBits = 23 := rfl
  dsimp only
  rw [hmin, hfb]
  generalize hbits : (if (sig == 0) = true then 0 else sig.log2 + 1) = bits
  by_cases hT : e + Int.ofNat bits - Int.ofNat (23 + 1) < -149
  · have hst' : st = false := by
      rcases hst with h | h
      · exact h
      · exfalso
        have h1 := log2_ge_23 h
        have : sig ≠ 0 := by omega
        simp [this] at hbits
        simp at hT; omega
    subst hst'
    have hsh : e - (-149 : ℤ) ≥ 0 := by omega
    simp only [hT, decide_true, ite_true, hsh, Bool.or_false, Bool.and_false, Bool.false_eq_true,
      ite_false]
    split_ifs <;> (unfold NoUFC; dsimp only; decide)
  · simp only [hT, decide_false, Bool.false_eq_true, ite_false, Bool.false_and]
    split_ifs <;> (unfold NoUFC; dsimp only; decide)

/-- `addFiniteDyadic` on two finite non-zero binary32 operands never sets `UFC`: when the exponents
differ by at most 52 the exact sum is passed (sticky clear, exponent `≥ -149`); otherwise the sum has
at least 52 significant bits and is far from tiny. -/
theorem addFiniteDyadic32_noUFC (sA : Bool) (mA : ℕ) (eA : ℤ) (sB : Bool) (mB : ℕ) (eB : ℤ)
    (hA : 0 < mA) (hB : 0 < mB) (hAlt : mA < 2 ^ 24) (hBlt : mB < 2 ^ 24)
    (heA : -149 ≤ eA) (heB : -149 ≤ eB) :
    NoUFC (addFiniteDyadic fpFormat32 .RNE sA mA eA sB mB eB).2 := by
  have hfb : fpFormat32.fracBits = 23 := rfl
  have key : ∀ (s1 : Bool) (m1 : ℕ) (e1 : ℤ) (s2 : Bool) (m2 : ℕ) (e2 : ℤ), e2 ≤ e1 → 0 < m1 →
      m2 < 2 ^ 24 → -149 ≤ e2 → NoUFC (addFiniteDyadic fpFormat32 .RNE s1 m1 e1 s2 m2 e2).2 := by
    intro s1 m1 e1 s2 m2 e2 h hm1 hm2 he2
    simp only [addFiniteDyadic, ge_iff_le, h, ite_true, hfb]
    have hm1s : 2 ^ 52 ≤ m1 <<< (e1 - e2).toNat ∨ (e1 - e2).toNat ≤ 2 * 23 + 6 := by
      by_cases hd : (e1 - e2).toNat ≤ 2 * 23 + 6
      · exact Or.inr hd
      · left; rw [Nat.shiftLeft_eq]
        calc 2 ^ 52 ≤ 1 * 2 ^ (e1 - e2).toNat := by
              rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ _ := Nat.mul_le_mul_right _ hm1
    have h52 : 2 ^ 52 ≤ m1 <<< (2 * 23 + 6) := by
      rw [Nat.shiftLeft_eq]; calc 2 ^ 52 = 1 * 2 ^ (2 * 23 + 6) := by norm_num
        _ ≤ _ := Nat.mul_le_mul_right _ hm1
    have hsh : ∀ rs : ℕ, (if rs > 256 then 0 else m2 >>> rs) < 2 ^ 24 := by
      intro rs; split
      · positivity
      · exact lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hm2
    have hsr : ∀ k : ℕ, m2 >>> k ≤ m2 := fun k => by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    have h1 := hsr ((e1 - e2).toNat - (2 * 23 + 6))
    split_ifs with hd <;> dsimp only <;> (try split_ifs) <;>
      first
      | (unfold NoUFC; decide)
      | (apply roundDyadic32_noUFC <;> (try simp only [Int.ofNat_eq_natCast]) <;>
          first
          | omega
          | exact Or.inl rfl
          | exact Or.inl trivial
          | (right; omega)
          | (right; exact le_trans (by norm_num) (le_trans h52 (Nat.le_add_right _ _)))
          | (exfalso; simp_all))
  by_cases h : eB ≤ eA
  · exact key sA mA eA sB mB eB h hA hBlt heB
  · have hs : addFiniteDyadic fpFormat32 .RNE sA mA eA sB mB eB =
        addFiniteDyadic fpFormat32 .RNE sB mB eB sA mA eA := by
      simp only [addFiniteDyadic, ge_iff_le, h, (by omega : eA ≤ eB), ite_true, ite_false]
    rw [hs]; exact key sB mB eB sA mA eA (by omega) hB hAlt heA

theorem unpackFp32_finite_facts {x : BitVec 32} {s : Bool} {m : ℕ} {e : ℤ}
    (h : fpFormat32.unpackFp x = .finite s m e) : 0 < m ∧ m < 2 ^ 24 ∧ -149 ≤ e := by
  rw [unpackFp32] at h
  split_ifs at h with h1 h2 h3 <;> cases h
  exact ⟨sig32_pos x h3, sig32_lt x, e32_ge x⟩

/-- **Binary32 `FADD` (`FPCR = 0`, RNE) never sets `UFC`**, for all operand pairs, read off AlphaProof
Code's `fpAdd`. (Tiny results of an addition are exact, and `roundDyadic` sets `UFC` only for tiny
and inexact results.) -/
theorem fpAdd32_noUFC (a b : BitVec 32) : NoUFC (fpAdd fpFormat32 .RNE a b).2 := by
  unfold fpAdd processNaNs2
  dsimp only
  split
  · rename_i heq
    split at heq <;> (simp only [Option.some.injEq, reduceCtorEq] at heq) <;> subst heq <;>
      (unfold NoUFC; dsimp only; decide)
  · repeat' split
    all_goals first | (unfold NoUFC; dsimp only; decide) | skip
    rename_i ha hb
    obtain ⟨h1, h2, h3⟩ := unpackFp32_finite_facts ha
    obtain ⟨h4, h5, h6⟩ := unpackFp32_finite_facts hb
    exact addFiniteDyadic32_noUFC _ _ _ _ _ _ h1 h4 h2 h5 h3 h6

/-! ## Flags within `IOC | OFC | IXC` -/

/-- `f` has no bit outside `IOC | OFC | IXC` (the v2.1 mask). -/
def JustFlagsV2_1 (f : BitVec 32) : Prop := f &&& ~~~V2_1.fpsrExcMask = 0#32

theorem not_mask_v2_1 : ~~~V2_1.fpsrExcMask = ~~~V2.fpsrExcMask ||| fpsrUFC := by
  unfold V2_1.fpsrExcMask V2.fpsrExcMask; decide

theorem justFlagsV2_1_of {f : BitVec 32} (h : JustFlags f) (hu : NoUFC f) : JustFlagsV2_1 f := by
  unfold JustFlagsV2_1; unfold JustFlags at h; unfold NoUFC at hu
  rw [not_mask_v2_1, BitVec.and_or_distrib_left, h, hu]; rfl

theorem noUFC_or {p q : BitVec 32} (hp : NoUFC p) (hq : NoUFC q) : NoUFC (p ||| q) := by
  unfold NoUFC at *
  rw [BitVec.and_comm] at *
  rw [BitVec.and_or_distrib_left, hp, hq]; rfl

theorem noUFC_zero : NoUFC 0#32 := by unfold NoUFC; decide

theorem justFlagsV2_1_of_fpAdd (a b : BitVec 32) : JustFlagsV2_1 (fpAdd fpFormat32 .RNE a b).2 :=
  justFlagsV2_1_of (fpAdd_flags_just _ _ _) (fpAdd32_noUFC _ _)

theorem SumTree.flags_noUFC (x : ℕ → BitVec 32) : ∀ t : SumTree, NoUFC (t.flags x)
  | .zero => noUFC_zero
  | .leaf _ => noUFC_zero
  | .add l r => noUFC_or (noUFC_or (SumTree.flags_noUFC x l) (SumTree.flags_noUFC x r))
      (fpAdd32_noUFC _ _)

/-- The flags of one call (`accFlags`) are within `IOC | OFC | IXC`. -/
theorem accFlags_justV2_1 (v : Variant) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) :
    JustFlagsV2_1 (accFlags v o n x) :=
  justFlagsV2_1_of (accFlags_just v o n x)
    (noUFC_or (SumTree.flags_noUFC x _) (fpAdd32_noUFC _ _))

/-! ## `+0` for signed-zero sums -/

/-- The tree contains at least one `zero` (`+0` constant) node: `zero`, or an addition one of whose
operands has the property. (Not "every root-to-leaf path meets a zero": the `||` needs only one.) -/
def SumTree.posZ : SumTree → Bool
  | .zero => true
  | .leaf _ => false
  | .add l r => l.posZ || r.posZ

theorem sign32_zero : sign32 0#32 = false := by decide

/-- `(±0) + (+0) = +0`. -/
theorem fadd32_posZero_right {a b : BitVec 32} (ha : IsZero32 a) (hb : IsZero32 b)
    (hs : sign32 b = false) : (fadd32 a b).1 = 0#32 := by
  rw [fadd32_zero_zero a b ha hb, hs, Bool.and_false]; rfl

theorem eval_posZ (x : ℕ → BitVec 32) :
    ∀ t : SumTree, t.posZ = true → (∀ i ∈ t.leaves, IsZero32 (x i)) → t.eval x = 0#32
  | .zero, _, _ => rfl
  | .leaf _, h, _ => by simp [SumTree.posZ] at h
  | .add l r, h, hz => by
    have hzl : ∀ i ∈ l.leaves, IsZero32 (x i) := fun i hi => hz i (by simp [SumTree.leaves, hi])
    have hzr : ∀ i ∈ r.leaves, IsZero32 (x i) := fun i hi => hz i (by simp [SumTree.leaves, hi])
    rw [eval_add']
    simp only [SumTree.posZ, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [eval_posZ x l h hzl]
      exact fadd32_posZero_left isZero32_zero sign32_zero (eval_isZero x r hzr)
    · rw [eval_posZ x r h hzr]
      exact fadd32_posZero_right (eval_isZero x l hzl) isZero32_zero sign32_zero

theorem posZ_addSeq : ∀ (cnt : ℕ) (acc : SumTree) (lo : ℕ), acc.posZ = true →
    (addSeq acc lo cnt).posZ = true
  | 0, _, _, h => h
  | cnt + 1, acc, lo, h => posZ_addSeq cnt _ _ (by simp [SumTree.posZ, h])

theorem posZ_addOrd (sw : Bool) {a : SumTree} (b : SumTree) (h : a.posZ = true) :
    (addOrd sw a b).posZ = true := by
  cases sw <;> simp [addOrd, SumTree.posZ, h]

theorem posZ_foldl_addOrd (f : SumTree × ℕ → Bool) :
    ∀ (l : List (SumTree × ℕ)) (acc : SumTree), acc.posZ = true →
      (l.foldl (fun fa pc => addOrd (f pc) fa pc.1) acc).posZ = true
  | [], _, h => h
  | _ :: l, _, h => posZ_foldl_addOrd f l _ (posZ_addOrd _ _ h)

/-- The vector path: `final_acc` starts at `+0` and is an operand of every later addition. -/
theorem vecInnerSum_posZ (v : Variant) (n : ℕ) : (vecInnerSum v n).posZ = true := by
  unfold vecInnerSum
  dsimp only
  exact posZ_foldl_addOrd (fun pc => decide (pc.2 ∈ v.hsumSwapped)) _ _
    (posZ_addSeq _ _ _ rfl)

theorem innerTree_posZ (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) :
    (innerTree v n).posZ = true := by
  unfold innerTree
  split
  · rename_i h
    rw [hv.1] at h
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  · exact vecInnerSum_posZ v n

/-! ## The sign of `∞` from the signs of the finite inputs -/

/-- The infinity of sign `s`. -/
def infOf (s : Bool) : BitVec 32 := if s then V2.negInf32 else V2.posInf32

/-- `a` is `infOf s`, or finite on the side of zero given by `s` (`≥ 0` for `false`, `≤ 0` for
`true`). -/
def SameSide (s : Bool) (a : BitVec 32) : Prop :=
  a = infOf s ∨ (IsFinite32 a ∧ (s = false → 0 ≤ toReal32 a) ∧ (s = true → toReal32 a ≤ 0))

theorem isInf32_infOf (s : Bool) : IsInf32 (infOf s) := by
  cases s <;> (unfold infOf IsInf32 exp32 frac32 V2.negInf32 V2.posInf32; decide)

theorem fadd32_sameSide {s : Bool} {a b : BitVec 32} (ha : SameSide s a) (hb : SameSide s b) :
    SameSide s (fadd32 a b).1 := by
  rcases ha with rfl | ⟨haf, ha1, ha2⟩
  · left
    rcases hb with rfl | ⟨hbf, -, -⟩
    · rw [fadd32_inf_inf_same _ _ (isInf32_infOf s) (isInf32_infOf s) rfl]
    · rw [fadd32_inf_left _ _ (isInf32_infOf s) hbf]
  rcases hb with rfl | ⟨hbf, hb1, hb2⟩
  · left; rw [fadd32_inf_right _ _ haf (isInf32_infOf s)]
  by_cases hov : |roundRNE32 (toReal32 a + toReal32 b)| < 2 ^ 128
  · obtain ⟨hf, hv⟩ := fadd32_finite a b haf hbf hov
    refine Or.inr ⟨hf, fun hs => ?_, fun hs => ?_⟩
    · rw [hv]; exact roundRNE32_nonneg (by linarith [ha1 hs, hb1 hs])
    · rw [hv]
      have : 0 ≤ roundRNE32 (-(toReal32 a + toReal32 b)) :=
        roundRNE32_nonneg (by linarith [ha2 hs, hb2 hs])
      rw [roundRNE32_neg] at this; linarith
  · left
    rw [fadd32_overflow a b haf hbf (not_lt.1 hov)]
    cases s
    · have : ¬ (toReal32 a + toReal32 b < 0) := by linarith [ha1 rfl, hb1 rfl]
      simp only [this, ite_false]; rfl
    · have hne : toReal32 a + toReal32 b ≠ 0 := by
        intro h0; rw [h0, roundRNE32_zero] at hov; norm_num at hov
      have : toReal32 a + toReal32 b < 0 := lt_of_le_of_ne (by linarith [ha2 rfl, hb2 rfl]) hne
      simp only [this, ite_true]; rfl

theorem toReal32_posZero : toReal32 0#32 = 0 := toReal32_zero_of _ ⟨by decide, by decide⟩

theorem eval_sameSide (s : Bool) (x : ℕ → BitVec 32) :
    ∀ t : SumTree, (∀ i ∈ t.leaves, SameSide s (x i)) → SameSide s (t.eval x)
  | .zero, _ => Or.inr ⟨GenericInf.isFinite32_zero, fun _ => by show 0 ≤ toReal32 0#32; rw [toReal32_posZero],
      fun _ => by show toReal32 0#32 ≤ 0; rw [toReal32_posZero]⟩
  | .leaf i, h => h i (by simp [SumTree.leaves])
  | .add l r, h => by
    rw [eval_add']
    exact fadd32_sameSide (eval_sameSide s x l fun i hi => h i (by simp [SumTree.leaves, hi]))
      (eval_sameSide s x r fun i hi => h i (by simp [SumTree.leaves, hi]))

/-- A value on side `s` that is not finite is `infOf s`. -/
theorem eq_infOf_of_sameSide {s : Bool} {a : BitVec 32} (h : SameSide s a) (hf : ¬ IsFinite32 a) :
    a = infOf s := by
  rcases h with h | ⟨h, -, -⟩
  · exact h
  · exact absurd h hf

end FPLean.TorchSum
