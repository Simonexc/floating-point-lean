import FPLean.Kernels.TorchSum.SpecV2
import FPLean.Kernels.TorchSum.T1V2
import FPLean.Kernels.TorchSum.Proofs.Special
import FPLean.Bridge.Proofs.FAdd32
import FPLean.Lemmas.SumTreeProofs
import FPLean.Kernels.TorchSum.SpecV2_2Binary
import FPLean.Kernels.TorchSum.SpecV2Superseded
import FPLean.Kernels.TorchSum.SpecV2_2Examples

/-!
# Lemmas for contract v2: FPSR exception bits, quiet NaNs, signed zeros, the sign of `∞`

* `fpAdd_flags_just`: AlphaProof Code's `fpAdd fmt .RNE` (any format) only ever returns flags among
  `IOC | OFC | UFC | IXC` (`V2.fpsrExcMask`), read off its definition (`processNaNs2`: `IOC` or `0`;
  `∞ - ∞`: `IOC`; `roundDyadic`: `0`, `OFC | IXC`, or `UFC?|IXC?`). Hence every tree's and every
  call's flags (`SumTree.flags`, `accFlags`) are justified.
* `fadd32_isQNaN_of_isNaN`: a NaN result of `fadd32` is quiet (quieted sNaN, propagated qNaN, or the
  default NaN of `∞ - ∞`; finite operands give a finite value or `±∞`).
* `eval_isZero`: a tree over signed zeros evaluates to a signed zero.
* `SumTree.eval_inf_sign` (generic trees): if every leaf is finite or the infinity `inf`, and the
  tree with every `inf` leaf replaced by its finite part (`+0`) has no overflow, then the tree
  evaluates to `inf` as soon as one leaf is `inf`, and to the finite-part value otherwise.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge AsmCore Arm64

/-! ## FPSR: justified exception bits -/

/-- `f` has no bit outside `IOC | OFC | UFC | IXC`. -/
def JustFlags (f : BitVec 32) : Prop := f &&& ~~~V2.fpsrExcMask = 0#32

theorem justFlags_ite {α : Type} {c : Prop} [Decidable c] {p q : α × BitVec 32}
    (hp : JustFlags p.2) (hq : JustFlags q.2) : JustFlags (if c then p else q).2 := by
  split <;> assumption

theorem justFlags_bite {c : Prop} [Decidable c] {p q : BitVec 32} (hp : JustFlags p)
    (hq : JustFlags q) : JustFlags (if c then p else q) := by
  split <;> assumption

theorem justFlags_or {p q : BitVec 32} (hp : JustFlags p) (hq : JustFlags q) : JustFlags (p ||| q) := by
  unfold JustFlags at *
  rw [BitVec.and_comm] at *
  rw [BitVec.and_or_distrib_left, hp, hq]; rfl

theorem justFlags_zero : JustFlags 0#32 := by unfold JustFlags; decide
theorem justFlags_ioc : JustFlags fpsrIOC := by unfold JustFlags V2.fpsrExcMask; decide
theorem justFlags_ofc : JustFlags fpsrOFC := by unfold JustFlags V2.fpsrExcMask; decide
theorem justFlags_ufc : JustFlags fpsrUFC := by unfold JustFlags V2.fpsrExcMask; decide
theorem justFlags_ixc : JustFlags fpsrIXC := by unfold JustFlags V2.fpsrExcMask; decide

theorem roundDyadic_flags_just (fmt : FpFormat) (rm : FpRoundMode) (s : Bool) (sig : ℕ) (e : ℤ)
    (st : Bool) : JustFlags (roundDyadic fmt rm s sig e st).2 := by
  unfold roundDyadic
  dsimp only
  -- closed leaves (`0#32`, `fpsrOFC ||| fpsrIXC`, `fpsrUFC`, `fpsrIXC`) are closed by `justFlags_zero`
  -- up to definitional unfolding (both sides of the equation evaluate to `0#32`)
  repeat (first | exact justFlags_zero | apply justFlags_ite | apply justFlags_or | apply justFlags_bite)

theorem addFiniteDyadic_flags_just (fmt : FpFormat) (rm : FpRoundMode) (sA : Bool) (mA : ℕ) (eA : ℤ)
    (sB : Bool) (mB : ℕ) (eB : ℤ) : JustFlags (addFiniteDyadic fmt rm sA mA eA sB mB eB).2 := by
  unfold addFiniteDyadic
  dsimp only
  repeat (first | exact roundDyadic_flags_just .. | exact justFlags_zero | apply justFlags_ite)

/-- **`FADD` sets only `IOC`, `OFC`, `UFC`, `IXC`** (AlphaProof Code's `fpAdd`, `FPCR = 0`, RNE,
any format). -/
theorem fpAdd_flags_just (fmt : FpFormat) (a b : BitVec fmt.width) :
    JustFlags (fpAdd fmt .RNE a b).2 := by
  unfold fpAdd processNaNs2
  dsimp only
  split
  · rename_i heq
    split at heq <;> (simp only [Option.some.injEq, reduceCtorEq] at heq) <;> subst heq <;>
      first | exact justFlags_zero | exact justFlags_ioc
  · repeat' split
    all_goals first | exact justFlags_zero | exact justFlags_ioc | exact addFiniteDyadic_flags_just ..

theorem SumTree.flags_just (x : ℕ → BitVec 32) : ∀ t : SumTree, JustFlags (t.flags x)
  | .zero => justFlags_zero
  | .leaf _ => justFlags_zero
  | .add l r => justFlags_or (justFlags_or (SumTree.flags_just x l) (SumTree.flags_just x r))
      (fpAdd_flags_just _ _ _)

theorem accFlags_just (v : Variant) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) :
    JustFlags (accFlags v o n x) :=
  justFlags_or (SumTree.flags_just x _) (fpAdd_flags_just _ _ _)

/-! ## Quiet NaNs -/

theorem isQNaN32_quiet {a : BitVec 32} (ha : IsNaN32 a) : IsQNaN32 (a ||| 0x00400000#32) := by
  refine ⟨isNaN32_quiet ha, ?_⟩
  unfold frac32
  rw [quiet_toNat]
  have h := Nat.testBit_eq_decide_div_mod_eq (x := (a.toNat ||| 2 ^ 22) % 2 ^ 23) (i := 22)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow] at h
  simp only [show (22 : ℕ) < 23 from by norm_num, decide_true, Bool.true_and, Bool.or_true] at h
  exact (decide_eq_true_iff.mp h.symm)

theorem isQNaN32_default : IsQNaN32 0x7FC00000#32 := by unfold IsQNaN32 IsNaN32 exp32 frac32; decide

theorem not_isNaN_of_isFinite {a : BitVec 32} (h : IsFinite32 a) : ¬ IsNaN32 a := fun hn => h hn.1
theorem not_isNaN_of_isInf {a : BitVec 32} (h : IsInf32 a) : ¬ IsNaN32 a := fun hn => hn.2 h.2

theorem isQNaN_of_not_isSNaN {a : BitVec 32} (ha : IsNaN32 a) (hs : ¬ IsSNaN32 a) : IsQNaN32 a := by
  have : frac32 a / 2 ^ 22 % 2 ≠ 0 := fun h => hs ⟨ha, h⟩
  exact ⟨ha, by omega⟩

theorem not_isNaN_inf_sel (c : Prop) [Decidable c] :
    ¬ IsNaN32 (if c then 0xFF800000#32 else 0x7F800000#32) := by
  split <;> (unfold IsNaN32 exp32 frac32; decide)

/-- **A NaN produced by `fadd32` is quiet.** -/
theorem fadd32_isQNaN_of_isNaN {a b : BitVec 32} (h : IsNaN32 (fadd32 a b).1) :
    IsQNaN32 (fadd32 a b).1 := by
  by_cases has : IsSNaN32 a
  · rw [fadd32_snan_left a b has]; exact isQNaN32_quiet has.1
  by_cases hbs : IsSNaN32 b
  · rw [fadd32_snan_right a b has hbs]; exact isQNaN32_quiet hbs.1
  by_cases han : IsNaN32 a
  · rw [fadd32_qnan_left a b (isQNaN_of_not_isSNaN han has) hbs]
    exact isQNaN_of_not_isSNaN han has
  by_cases hbn : IsNaN32 b
  · rw [fadd32_qnan_right a b han (isQNaN_of_not_isSNaN hbn hbs)]
    exact isQNaN_of_not_isSNaN hbn hbs
  rcases classify32 a with ha | ha | ha
  · exact absurd ha han
  · rcases classify32 b with hb | hb | hb
    · exact absurd hb hbn
    · by_cases hs : sign32 a = sign32 b
      · rw [fadd32_inf_inf_same a b ha hb hs] at h; exact absurd h (not_isNaN_of_isInf ha)
      · rw [fadd32_inf_inf_opp a b ha hb hs]; exact isQNaN32_default
    · rw [fadd32_inf_left a b ha hb] at h; exact absurd h (not_isNaN_of_isInf ha)
  · rcases classify32 b with hb | hb | hb
    · exact absurd hb hbn
    · rw [fadd32_inf_right a b ha hb] at h; exact absurd h (not_isNaN_of_isInf hb)
    · by_cases hfin : IsFinite32 (fadd32 a b).1
      · exact absurd h (not_isNaN_of_isFinite hfin)
      · rw [fadd32_overflow a b ha hb (not_lt.1 (mt (fadd32_isFinite_iff a b ha hb).2 hfin))] at h
        exact absurd h (not_isNaN_inf_sel _)

/-! ## Signed zeros -/

theorem isZero32_zero : IsZero32 0#32 := by unfold IsZero32 exp32 frac32; decide

theorem fadd32_isZero {a b : BitVec 32} (ha : IsZero32 a) (hb : IsZero32 b) :
    IsZero32 (fadd32 a b).1 := by
  rw [fadd32_zero_zero a b ha hb]
  split <;> (unfold IsZero32 exp32 frac32; decide)

/-- `+0 ⊕ (±0) = +0` (and `(±0) ⊕ (±0)` with a `+0` left operand). -/
theorem fadd32_posZero_left {a b : BitVec 32} (ha : IsZero32 a) (hs : sign32 a = false)
    (hb : IsZero32 b) : (fadd32 a b).1 = 0#32 := by
  rw [fadd32_zero_zero a b ha hb, hs]; rfl

theorem eval_isZero (x : ℕ → BitVec 32) :
    ∀ t : SumTree, (∀ i ∈ t.leaves, IsZero32 (x i)) → IsZero32 (t.eval x)
  | .zero, _ => isZero32_zero
  | .leaf i, h => h i (by simp [SumTree.leaves])
  | .add l r, h => by
    rw [eval_add']
    exact fadd32_isZero (eval_isZero x l fun i hi => h i (by simp [SumTree.leaves, hi]))
      (eval_isZero x r fun i hi => h i (by simp [SumTree.leaves, hi]))

/-! ## The sign of `∞` (generic trees) -/

namespace GenericInf

open FPLean.Lemmas FPLean.Lemmas.SumTree

variable {α : Type}

theorem isFinite32_zero : IsFinite32 0#32 := by unfold IsFinite32 exp32; decide

theorem eval_finite_of_noOverflow (y : α → BitVec 32) :
    ∀ t : FPLean.Lemmas.SumTree α, t.LeavesFinite y → t.NoOverflow y → IsFinite32 (t.eval y)
  | .zero, _, _ => isFinite32_zero
  | .leaf i, hl, _ => hl i (by simp [FPLean.Lemmas.SumTree.leaves])
  | .add _ _, _, ho => ho.2.2

/-- Every leaf is either unchanged in `y` or equals `inf` in `x`; `y` has finite leaves and no
overflow. Then: a tree containing an `inf` leaf evaluates (under `x`) to `inf`; a tree without one
evaluates as under `y`. -/
theorem eval_inf_sign (x y : α → BitVec 32) (inf : BitVec 32) (hinf : IsInf32 inf) :
    ∀ t : FPLean.Lemmas.SumTree α, (∀ i ∈ t.leaves, y i = x i ∨ x i = inf) →
      t.LeavesFinite y → t.NoOverflow y →
      ((∃ i ∈ t.leaves, x i = inf) → t.eval x = inf) ∧
        ((∀ i ∈ t.leaves, x i ≠ inf) → t.eval x = t.eval y)
  | .zero, _, _, _ => ⟨fun ⟨_, hi, _⟩ => by simp [FPLean.Lemmas.SumTree.leaves] at hi, fun _ => rfl⟩
  | .leaf i, hxy, _, _ => by
    refine ⟨fun ⟨j, hj, hji⟩ => ?_, fun h => ?_⟩
    · simp [FPLean.Lemmas.SumTree.leaves] at hj; subst hj; exact hji
    · have hi : i ∈ (FPLean.Lemmas.SumTree.leaf i : FPLean.Lemmas.SumTree α).leaves := by
        simp [FPLean.Lemmas.SumTree.leaves]
      rcases hxy i hi with h' | h'
      · exact h'.symm
      · exact absurd h' (h i hi)
  | .add l r, hxy, hlf, ho => by
    have hxl : ∀ i ∈ l.leaves, y i = x i ∨ x i = inf :=
      fun i hi => hxy i (by simp [FPLean.Lemmas.SumTree.leaves, hi])
    have hxr : ∀ i ∈ r.leaves, y i = x i ∨ x i = inf :=
      fun i hi => hxy i (by simp [FPLean.Lemmas.SumTree.leaves, hi])
    have hll : l.LeavesFinite y := fun i hi => hlf i (by simp [FPLean.Lemmas.SumTree.leaves, hi])
    have hlr : r.LeavesFinite y := fun i hi => hlf i (by simp [FPLean.Lemmas.SumTree.leaves, hi])
    obtain ⟨l1, l2⟩ := eval_inf_sign x y inf hinf l hxl hll ho.1
    obtain ⟨r1, r2⟩ := eval_inf_sign x y inf hinf r hxr hlr ho.2.1
    have hfl := eval_finite_of_noOverflow y l hll ho.1
    have hfr := eval_finite_of_noOverflow y r hlr ho.2.1
    have key : ∀ (A B : Prop), (A → l.eval x = inf) → (¬ A → l.eval x = l.eval y) →
        (B → r.eval x = inf) → (¬ B → r.eval x = r.eval y) →
        ((A ∨ B) → (FPLean.Lemmas.SumTree.add l r).eval x = inf) ∧
          (¬ A → ¬ B → (FPLean.Lemmas.SumTree.add l r).eval x = (FPLean.Lemmas.SumTree.add l r).eval y) := by
      intro A B hA hA' hB hB'
      simp only [FPLean.Lemmas.SumTree.eval]
      refine ⟨fun hAB => ?_, fun nA nB => by rw [hA' nA, hB' nB]⟩
      by_cases a : A <;> by_cases b : B
      · rw [hA a, hB b, fadd32_inf_inf_same inf inf hinf hinf rfl]
      · rw [hA a, hB' b, fadd32_inf_left inf _ hinf hfr]
      · rw [hA' a, hB b, fadd32_inf_right _ inf hfl hinf]
      · exact absurd hAB (by tauto)
    obtain ⟨k1, k2⟩ := key (∃ i ∈ l.leaves, x i = inf) (∃ i ∈ r.leaves, x i = inf) l1
      (fun h => l2 fun i hi hx => h ⟨i, hi, hx⟩) r1 (fun h => r2 fun i hi hx => h ⟨i, hi, hx⟩)
    refine ⟨fun ⟨i, hi, hx⟩ => k1 ?_, fun h => k2 (fun ⟨i, hi, hx⟩ => h i ?_ hx)
      (fun ⟨i, hi, hx⟩ => h i ?_ hx)⟩
    · simp only [FPLean.Lemmas.SumTree.leaves, List.mem_append] at hi
      exact hi.imp (fun hi => ⟨i, hi, hx⟩) (fun hi => ⟨i, hi, hx⟩)
    · simp [FPLean.Lemmas.SumTree.leaves, hi]
    · simp [FPLean.Lemmas.SumTree.leaves, hi]

end GenericInf

end FPLean.TorchSum
