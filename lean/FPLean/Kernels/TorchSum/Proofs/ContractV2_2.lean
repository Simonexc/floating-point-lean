import FPLean.Kernels.TorchSum.SpecV2_2
import FPLean.Kernels.TorchSum.Proofs.MutantsV2
import FPLean.Kernels.TorchSum.SpecV2_2Binary
import FPLean.Kernels.TorchSum.SpecV2Superseded
import FPLean.Kernels.TorchSum.SpecV2_2Examples
import FPLean.Kernels.TorchSum.T1V2Default

/-!
# Draft contract v2.2: monotone rounding, the sign of `∞`, model contract, v2.2 ⇒ v2.1, T1 ⇒ v2.2

* `roundRNE32_mono`: below the overflow threshold, RNE rounding is monotone (from the
  nearest-value property `roundRNE32_nearest`).
* `GenericInf.eval_lower` (generic trees): if every leaf is the infinity `inf` or finite and
  (oriented by the sign of `inf`) on the far side of a finite leaf of a second tree `y` with no
  overflow, then the tree evaluates to `inf` or to a finite value on the far side of `y`'s value. So
  no subtree reaches the opposite infinity.
* `accSum_infSign`: one call satisfies the v2.2 clause; `accSum_sumPostV2_2`,
  `torchSumContractV2_2_neonWheel`: the model contract v2.2.
* `sumPostV2_1_of_V2_2`, `torchSumContractV2_1_of_V2_2`, `visContractV2_1_of_V2_2`: v2.2 ⇒ v2.1.
* `visContractV2_2_of_visT1V2`: T1 (v2 shape) ⇒ binary contract v2.2.
* `v2_2_kills_negInf_astra`, `v2_1_allows_negInf_astra`: on `o = +0`,
  `[+∞, maxFinite, -1, +0]`, v2.2 rejects `-∞` and v2.1 accepts it; the model returns `+∞`
  (`astraX_eval`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas AsmCore Arm64

attribute [local irreducible] ovfThreshold32

/-! ## Monotonicity of RNE rounding -/

/-- **RNE rounding is monotone** below the overflow threshold. -/
theorem roundRNE32_mono {r s : ℝ} (hrs : r ≤ s) (hr : |r| < 2 ^ 128 - 2 ^ 103)
    (hs : |s| < 2 ^ 128 - 2 ^ 103) : roundRNE32 r ≤ roundRNE32 s := by
  by_contra hc
  rw [not_le] at hc
  set a := roundRNE32 r
  set b := roundRNE32 s
  have h1 : |r - a| ≤ |r - b| := roundRNE32_nearest r (roundRNE32_mem_F32 s hs)
  have h2 : |s - b| ≤ |s - a| := roundRNE32_nearest s (roundRNE32_mem_F32 r hr)
  have q1 : (r - a) ^ 2 ≤ (r - b) ^ 2 := by
    rw [← sq_abs (r - a), ← sq_abs (r - b)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have q2 : (s - b) ^ 2 ≤ (s - a) ^ 2 := by
    rw [← sq_abs (s - b), ← sq_abs (s - a)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hab : 0 < a - b := by linarith
  -- `q1`: `2r ≥ a + b`; `q2`: `2s ≤ a + b`
  have e1 : (a + b - 2 * r) * (a - b) ≤ 0 := by nlinarith
  have e2 : 0 ≤ (a + b - 2 * s) * (a - b) := by nlinarith
  have f1 : a + b - 2 * r ≤ 0 := by
    by_contra h; rw [not_le] at h; nlinarith
  have f2 : 0 ≤ a + b - 2 * s := by
    by_contra h; rw [not_le] at h; nlinarith
  have hrs' : r = s := by linarith
  have hab2 : a = b := by simp only [a, b, hrs']
  linarith

/-! ## Orientation by the sign of an infinity -/

/-- `-1` for `true`, `1` for `false`. -/
noncomputable def sgnR (s : Bool) : ℝ := if s then -1 else 1

theorem sgnR_round (s : Bool) (r : ℝ) : sgnR s * roundRNE32 r = roundRNE32 (sgnR s * r) := by
  cases s <;> simp [sgnR, roundRNE32_neg]

theorem abs_sgnR_mul (s : Bool) (r : ℝ) : |sgnR s * r| = |r| := by
  cases s <;> simp [sgnR]

/-- A binary32 value, oriented by its own sign, is non-negative. -/
theorem sgnR_sign_mul_toReal32_nonneg (a : BitVec 32) : 0 ≤ sgnR (sign32 a) * toReal32 a := by
  unfold toReal32 sgnR
  cases sign32 a <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    (split_ifs <;> first | positivity | (ring_nf; positivity))

theorem isInf32_7F800000 : IsInf32 0x7F800000#32 := by unfold IsInf32 exp32 frac32; decide
theorem isInf32_FF800000 : IsInf32 0xFF800000#32 := by unfold IsInf32 exp32 frac32; decide

/-- One addition of finite operands: if `a, b` are (oriented by `inf`) at least `c, d`, and `c + d`
does not overflow, then `a + b` is `inf` or finite and at least `c + d`. -/
theorem fadd32_lower (inf : BitVec 32) (hinf : IsInf32 inf) {a b c d : BitVec 32}
    (ha : IsFinite32 a) (hb : IsFinite32 b) (hc : IsFinite32 c) (hd : IsFinite32 d)
    (hcd : IsFinite32 (fadd32 c d).1)
    (hca : sgnR (sign32 inf) * toReal32 c ≤ sgnR (sign32 inf) * toReal32 a)
    (hdb : sgnR (sign32 inf) * toReal32 d ≤ sgnR (sign32 inf) * toReal32 b) :
    (fadd32 a b).1 = inf ∨ (IsFinite32 (fadd32 a b).1 ∧
      sgnR (sign32 inf) * toReal32 (fadd32 c d).1 ≤ sgnR (sign32 inf) * toReal32 (fadd32 a b).1) := by
  set σ := sgnR (sign32 inf)
  have hcdlt : |roundRNE32 (toReal32 c + toReal32 d)| < 2 ^ 128 := (fadd32_isFinite_iff c d hc hd).1 hcd
  have hcd' : |toReal32 c + toReal32 d| < 2 ^ 128 - 2 ^ 103 := (roundRNE32_lt_iff _).1 hcdlt
  have hvcd := (fadd32_finite c d hc hd hcdlt).2
  have hle : σ * (toReal32 c + toReal32 d) ≤ σ * (toReal32 a + toReal32 b) := by
    rw [mul_add, mul_add]; linarith
  by_cases hov : |roundRNE32 (toReal32 a + toReal32 b)| < 2 ^ 128
  · right
    obtain ⟨hf, hv⟩ := fadd32_finite a b ha hb hov
    refine ⟨hf, ?_⟩
    rw [hv, hvcd, sgnR_round, sgnR_round]
    exact roundRNE32_mono hle (by rw [abs_sgnR_mul]; exact hcd')
      (by rw [abs_sgnR_mul]; exact (roundRNE32_lt_iff _).1 hov)
  · left
    have hab' : 2 ^ 128 - 2 ^ 103 ≤ |toReal32 a + toReal32 b| :=
      not_lt.1 (mt (roundRNE32_lt_iff _).2 hov)
    have hpos : 0 < σ * (toReal32 a + toReal32 b) := by
      by_contra hn
      rw [not_lt] at hn
      have e1 := abs_of_nonpos hn
      rw [abs_sgnR_mul] at e1
      have e2 := neg_abs_le (σ * (toReal32 c + toReal32 d))
      rw [abs_sgnR_mul] at e2
      linarith
    rw [fadd32_overflow a b ha hb (not_lt.1 hov)]
    cases hs : sign32 inf
    · have hσ : σ = 1 := by simp [σ, sgnR, hs]
      rw [hσ, one_mul] at hpos
      have : ¬ (toReal32 a + toReal32 b < 0) := by linarith
      simp only [this, ite_false]
      exact inf_eq_of_sign isInf32_7F800000 hinf (by rw [hs]; decide)
    · have hσ : σ = -1 := by simp [σ, sgnR, hs]
      rw [hσ] at hpos
      have : toReal32 a + toReal32 b < 0 := by linarith
      simp only [this, ite_true]
      exact inf_eq_of_sign isInf32_FF800000 hinf (by rw [hs]; decide)

/-! ## Generic trees -/

namespace GenericInf

open FPLean.Lemmas FPLean.Lemmas.SumTree

variable {α : Type}

/-- Every leaf of `x` is `inf`, or finite and (oriented by `inf`) at least the finite leaf of `y`;
`y` has finite leaves and no overflow. Then the tree evaluates (under `x`) to `inf`, or to a finite
value at least its value under `y`. -/
theorem eval_lower (x y : α → BitVec 32) (inf : BitVec 32) (hinf : IsInf32 inf) :
    ∀ t : FPLean.Lemmas.SumTree α,
      (∀ i ∈ t.leaves, x i = inf ∨
        (IsFinite32 (x i) ∧ sgnR (sign32 inf) * toReal32 (y i) ≤ sgnR (sign32 inf) * toReal32 (x i))) →
      t.LeavesFinite y → t.NoOverflow y →
      t.eval x = inf ∨ (IsFinite32 (t.eval x) ∧
        sgnR (sign32 inf) * toReal32 (t.eval y) ≤ sgnR (sign32 inf) * toReal32 (t.eval x))
  | .zero, _, _, _ => Or.inr ⟨isFinite32_zero, le_refl _⟩
  | .leaf i, h, _, _ => h i (by simp [FPLean.Lemmas.SumTree.leaves])
  | .add l r, hxy, hlf, ho => by
    have hll : l.LeavesFinite y := fun i hi => hlf i (by simp [FPLean.Lemmas.SumTree.leaves, hi])
    have hlr : r.LeavesFinite y := fun i hi => hlf i (by simp [FPLean.Lemmas.SumTree.leaves, hi])
    have ihl := eval_lower x y inf hinf l
      (fun i hi => hxy i (by simp [FPLean.Lemmas.SumTree.leaves, hi])) hll ho.1
    have ihr := eval_lower x y inf hinf r
      (fun i hi => hxy i (by simp [FPLean.Lemmas.SumTree.leaves, hi])) hlr ho.2.1
    have hfl := eval_finite_of_noOverflow y l hll ho.1
    have hfr := eval_finite_of_noOverflow y r hlr ho.2.1
    have hcd : IsFinite32 (fadd32 (l.eval y) (r.eval y)).1 := ho.2.2
    show (fadd32 (l.eval x) (r.eval x)).1 = inf ∨ (IsFinite32 (fadd32 (l.eval x) (r.eval x)).1 ∧
      sgnR (sign32 inf) * toReal32 (fadd32 (l.eval y) (r.eval y)).1 ≤
        sgnR (sign32 inf) * toReal32 (fadd32 (l.eval x) (r.eval x)).1)
    rcases ihl with hl | ⟨hl, hl'⟩ <;> rcases ihr with hr | ⟨hr, hr'⟩
    · left; rw [hl, hr, fadd32_inf_inf_same inf inf hinf hinf rfl]
    · left; rw [hl, fadd32_inf_left inf _ hinf hr]
    · left; rw [hr, fadd32_inf_right _ inf hl hinf]
    · exact fadd32_lower inf hinf hl hr hfl hfr hcd hl' hr'

end GenericInf

/-! ## One call -/

theorem oppFinPart_isFinite (inf a : BitVec 32) : IsFinite32 (V2_2.oppFinPart inf a) := by
  unfold V2_2.oppFinPart; split
  · exact (by assumption : IsFinite32 a ∧ _).1
  · exact GenericInf.isFinite32_zero

/-- A finite input is, oriented by `inf`, at least its opposite-sign part. -/
theorem oppFinPart_le (inf a : BitVec 32) (ha : IsFinite32 a) :
    sgnR (sign32 inf) * toReal32 (V2_2.oppFinPart inf a) ≤ sgnR (sign32 inf) * toReal32 a := by
  unfold V2_2.oppFinPart
  split
  · exact le_refl _
  · rename_i h
    have hs : sign32 a = sign32 inf := by
      by_contra hne; exact h ⟨ha, hne⟩
    rw [toReal32_zero, mul_zero, ← hs]
    exact sgnR_sign_mul_toReal32_nonneg a

section Call
variable (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) (o : BitVec 32) (x : ℕ → BitVec 32)
include hv hn

/-- **One call satisfies the v2.2 sign-of-`∞` clause.** -/
theorem accSum_infSign (inf : BitVec 32) (hinf : IsInf32 inf) (hany : V2.AnyInput o n x (· = inf))
    (hall : V2.AllInputs o n x fun a => IsFinite32 a ∨ a = inf)
    (hov : (1 + u32) ^ V2.refDepthD n *
      (|toReal32 (V2_2.oppFinPart inf o)| + V2.absSum n (fun i => V2_2.oppFinPart inf (x i))) <
        ovfThreshold32) :
    accSum v o n x = inf := by
  set t := SumTree.ofTorch (accTree v n)
  set x' := extIn o n x
  set y : ℕ → BitVec 32 := fun i => V2_2.oppFinPart inf (x' i)
  have hperm : t.leaves.Perm (List.range (n + 1)) := by
    rw [SumTree.leaves_ofTorch]; exact accTree_perm v hv hn
  have hlf : t.LeavesFinite y := fun i _ => oppFinPart_isFinite _ _
  have hdep : t.depthNZ ≤ V2.refDepthD n :=
    (SumTree.depthNZ_le_depth _).trans (by rw [SumTree.depth_ofTorch]; exact accTree_depth v hv hn)
  have hsum : t.sumAbs y =
      |toReal32 (V2_2.oppFinPart inf o)| + V2.absSum n (fun i => V2_2.oppFinPart inf (x i)) := by
    obtain ⟨-, habs⟩ := sumTree_coverage_holds (n + 1) y t hperm
    rw [habs]
    have : ∀ i, y i = extIn (V2_2.oppFinPart inf o) n (fun i => V2_2.oppFinPart inf (x i)) i :=
      fun i => by simp only [y, x', extIn]; split <;> rfl
    simp only [this]
    rw [sum_extIn (fun a => |toReal32 a|)]; rfl
  have hno : t.NoOverflow y := sumTree_noOverflowSuff_holds _ _ _ hdep hlf (by rw [hsum]; exact hov)
  have hxy : ∀ i ∈ t.leaves, x' i = inf ∨
      (IsFinite32 (x' i) ∧ sgnR (sign32 inf) * toReal32 (y i) ≤ sgnR (sign32 inf) * toReal32 (x' i)) :=
    fun i _ => by
      rcases extIn_mem _ o n x hall i with hf | he
      · exact Or.inr ⟨hf, oppFinPart_le inf _ hf⟩
      · exact Or.inl he
  have hres := GenericInf.eval_lower x' y inf hinf t hxy hlf hno
  rw [SumTree.eval_ofTorch, accTree_eval v hv hn] at hres
  rcases hres with h | ⟨hf, -⟩
  · exact h
  · exfalso
    refine accSum_nonfinite v hv hn o x ?_ hf
    rcases hany with h | ⟨i, hi, h⟩
    · exact Or.inl (by rw [h]; exact not_isFinite_of_isInf hinf)
    · exact Or.inr ⟨i, hi, by rw [h]; exact not_isFinite_of_isInf hinf⟩

/-- **One call satisfies the v2.2 post**, for every initial `o` and `n ≥ 1`. -/
theorem accSum_sumPostV2_2 : V2_2.SumPostV2_2 o n x (accSum v o n x) :=
  ⟨accSum_sumPostV2_1 v hv hn o x, fun inf hinf hany hall hov =>
    accSum_infSign v hv hn o x inf hinf hany hall hov⟩

end Call

/-! ## The model-level contract v2.2 -/

theorem sumPostV2_2_empty (x : ℕ → BitVec 32) : V2_2.SumPostV2_2 0#32 0 x 0#32 := by
  refine ⟨sumPostV2_1_empty x, fun inf hinf hany => ?_⟩
  rcases hany with h | ⟨i, hi, _⟩
  · exact absurd (h ▸ hinf) (fun hi => GenericInf.isFinite32_zero hi.1)
  · exact absurd hi (Nat.not_lt_zero _)

theorem torchSumContractV2_2 (v : Variant) (hv : v.IsNeonFamily) :
    V2_2.TorchSumContractV2_2 (torchSum v) := by
  refine ⟨fun x => rfl, fun n x => ?_⟩
  by_cases hn : n = 0
  · subst hn; exact sumPostV2_2_empty x
  · rw [torchSum_eq_accSum v hn]; exact accSum_sumPostV2_2 v hv hn 0#32 x

/-- **Model-level contract v2.2 for the wheel's operand order.** -/
theorem torchSumContractV2_2_neonWheel : V2_2.TorchSumContractV2_2 (torchSum .neonWheel) :=
  torchSumContractV2_2 _ neonWheel_isNeonFamily

/-! ## v2.2 ⇒ v2.1 (⇒ v2) -/

/-- **The v2.2 post implies the v2.1 post.** -/
theorem sumPostV2_1_of_V2_2 {o : BitVec 32} {n : ℕ} {x : ℕ → BitVec 32} {r : BitVec 32}
    (h : V2_2.SumPostV2_2 o n x r) : V2_1.SumPostV2_1 o n x r := h.1

/-- **Model contract v2.2 implies model contract v2.1**, for any function. -/
theorem torchSumContractV2_1_of_V2_2 (f : ℕ → (ℕ → BitVec 32) → BitVec 32)
    (h : V2_2.TorchSumContractV2_2 f) : V2_1.TorchSumContractV2_1 f :=
  ⟨h.1, fun n x => (h.2 n x).1⟩

/-- **Binary contract v2.2 implies binary contract v2.1** (any entry invariant and frame). -/
theorem visContractV2_1_of_V2_2 {ei : State → Prop} {sn : ℕ} {code : List (BitVec 8)}
    (h : V2_2.VisContractWith ei sn code) : V2_1.VisContractWith ei sn code := by
  intro xs o entry hal hfit
  exact subroutineOkExt_mono (spec := V2.visSpec sn xs o (V2_2.visContractPost xs o))
    (spec' := V2.visSpec sn xs o (V2_1.visContractPost xs o)) (fun _ h => h) (fun _ h => h)
    (fun _ _ _ h => h) (fun a s0 sf => visPost_mono (sn := sn) (xs := xs)
      (fun _ _ _ hq => ⟨hq.1.1, hq.2⟩) a s0 sf)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (h xs o entry hal hfit)

theorem visContractV2_1_SVE128_of_V2_2 (code : List (BitVec 8))
    (h : V2_2.VisContractV2_2_SVE128 code) : V2_1.VisContractV2_1_SVE128 code :=
  visContractV2_1_of_V2_2 h

theorem visContractV2_1_DEFAULT_of_V2_2 (code : List (BitVec 8))
    (h : V2_2.VisContractV2_2_DEFAULT code) : V2_1.VisContractV2_1_DEFAULT code :=
  visContractV2_1_of_V2_2 h

/-! ## T1 ⇒ binary contract v2.2 -/

theorem visT1PostV2_imp_V2_2 {xs : List (BitVec 32)} {o : BitVec 32} {s0 sf : State} {r : BitVec 32}
    (hn : xs.length ≠ 0) (h : visT1PostV2 xs o s0 sf r) : V2_2.visContractPost xs o s0 sf r := by
  obtain ⟨hr, hf⟩ := h
  subst hr
  exact ⟨accSum_sumPostV2_2 _ neonWheel_isNeonFamily hn o _, ⟨_, accFlags_justV2_1 _ _ _ _, hf⟩⟩

/-- **T1 (v2 shape) ⇒ binary contract v2.2**, any entry invariant and frame size. -/
theorem visContractV2_2_of_visT1V2 {ei : State → Prop} {sn : ℕ} {code : List (BitVec 8)}
    (h : VisT1V2With ei sn code) : V2_2.VisContractWith ei sn code := by
  intro xs o entry hal hfit
  by_cases hn : 4 ≤ xs.length
  · have hn0 : xs.length ≠ 0 := by omega
    exact subroutineOkExt_mono (spec := V2.visSpec sn xs o (visT1PostV2 xs o))
      (spec' := V2.visSpec sn xs o (V2_2.visContractPost xs o)) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ h => h) (fun a s0 sf => visPost_mono (sn := sn) (xs := xs) (Q := visT1PostV2 xs o)
        (Q' := V2_2.visContractPost xs o) (fun _ _ _ => visT1PostV2_imp_V2_2 hn0) a s0 sf)
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (h xs o entry hal hfit)
  · exact visSpec_vacuous hn

theorem visContractV2_2_SVE128_of_visT1V2 (code : List (BitVec 8)) (h : VisT1V2_SVE128 code) :
    V2_2.VisContractV2_2_SVE128 code := visContractV2_2_of_visT1V2 h

theorem visContractV2_2_DEFAULT_of_visT1V2 (code : List (BitVec 8)) (h : VisT1V2_DEFAULT code) :
    V2_2.VisContractV2_2_DEFAULT code := visContractV2_2_of_visT1V2 h

/-! ## Round-3 example: `o = +0`, `[+∞, maxFinite, -1, +0]` -/

theorem astraX_eval : torchSum .neonWheel 4 V2_2.astraX = V2.posInf32 := by decide +kernel

theorem toReal32_negOne : toReal32 0xBF800000#32 = -1 := by
  have h1 : sign32 0xBF800000#32 = true := by decide
  have h2 : exp32 0xBF800000#32 = 127 := by decide
  have h3 : frac32 0xBF800000#32 = 0 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

/-- **v2.2 rejects `-∞` on `[+∞, maxFinite, -1, +0]`** (`o = +0`): the only opposite-sign
(negative) finite input is `-1`, and `(1+u)^15 · 1 < 2^128 - 2^103`. -/
theorem v2_2_kills_negInf_astra : ¬ V2_2.SumPostV2_2 0#32 4 V2_2.astraX V2.negInf32 := by
  intro h
  have hall : V2.AllInputs 0#32 4 V2_2.astraX (fun a => IsFinite32 a ∨ a = V2.posInf32) :=
    ⟨Or.inl GenericInf.isFinite32_zero, fun i hi => by
      interval_cases i
      · exact Or.inr rfl
      all_goals exact Or.inl (by decide)⟩
  have hp0 : V2_2.oppFinPart V2.posInf32 (V2_2.astraX 0) = 0#32 := by decide
  have hp1 : V2_2.oppFinPart V2.posInf32 (V2_2.astraX 1) = 0#32 := by decide
  have hp2 : V2_2.oppFinPart V2.posInf32 (V2_2.astraX 2) = 0xBF800000#32 := by decide
  have hp3 : V2_2.oppFinPart V2.posInf32 (V2_2.astraX 3) = 0#32 := by decide
  have hpo : V2_2.oppFinPart V2.posInf32 0#32 = 0#32 := by decide
  have hD : V2.refDepthD 4 = 15 := by decide
  have hov : (1 + u32) ^ V2.refDepthD 4 * (|toReal32 (V2_2.oppFinPart V2.posInf32 0#32)| +
      V2.absSum 4 (fun i => V2_2.oppFinPart V2.posInf32 (V2_2.astraX i))) < ovfThreshold32 := by
    unfold V2.absSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp0, hp1, hp2, hp3, hpo, hD,
      toReal32_zero, toReal32_negOne, abs_zero, abs_neg, abs_one, zero_add, add_zero, mul_one,
      u32_eq, ovfThreshold32]
    norm_num
  have := h.2 V2.posInf32 isInf32_7F800000 (Or.inr ⟨0, by norm_num, rfl⟩) hall hov
  exact absurd this (by decide)

/-- **v2.1 accepts `-∞` on `[+∞, maxFinite, -1, +0]`** (`o = +0`): clause 6 fails its test on the
whole finite part (`(1+u)^15 · (maxFinite + 1) ≥ 2^128 - 2^103`), clause 7 fails on `-1`, clause 8
and the other clauses do not decide the sign. -/
theorem v2_1_allows_negInf_astra : V2_1.SumPostV2_1 0#32 4 V2_2.astraX V2.negInf32 := by
  have hx0 : ¬ IsFinite32 (V2_2.astraX 0) := by decide
  have hacc : ∀ k, V2.AccuracyPost k 0#32 4 V2_2.astraX V2.negInf32 :=
    fun _ hadm => absurd (hadm.1.2 0 (by norm_num)) hx0
  have hnan : ∀ i < 4, ¬ IsNaN32 (V2_2.astraX i) := fun i hi => by
    interval_cases i <;> (apply not_isNaN_of_decide; unfold V2_2.astraX V2.xsFun exp32 frac32; decide)
  have hneg : ∀ i < 4, V2_2.astraX i ≠ V2.negInf32 := fun i hi => by interval_cases i <;> decide
  have hnoNeg : ¬ V2.AnyInput 0#32 4 V2_2.astraX (· = V2.negInf32) := by
    rintro (h | ⟨i, hi, h⟩)
    · exact absurd h (by decide)
    · exact absurd h (hneg i hi)
  refine ⟨hacc _, fun hadm => absurd (hadm.1.2 0 (by norm_num)) hx0, hacc _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro hz
    exact absurd (hz.2 0 (by norm_num)) (by unfold V2_2.astraX V2.xsFun IsZero32 exp32 frac32; decide)
  · rintro (h | ⟨i, hi, h⟩)
    · exact absurd h (not_isNaN_of_decide (by unfold exp32 frac32; decide))
    · exact absurd h (hnan i hi)
  · intro h; exact absurd h (not_isNaN_of_decide (by unfold V2.negInf32 exp32 frac32; decide))
  · intro _; decide
  · intro _ hq; exact absurd hq hnoNeg
  · intro inf _ _ hall hov
    exfalso
    have hinf : inf = V2.posInf32 := by
      rcases hall.2 0 (by norm_num) with h | h
      · exact absurd h hx0
      · exact h.symm
    subst hinf
    have hf0 : V2.finPart (V2_2.astraX 0) = 0#32 := by decide
    have hf1 : V2.finPart (V2_2.astraX 1) = 0x7F7FFFFF#32 := by decide
    have hf2 : V2.finPart (V2_2.astraX 2) = 0xBF800000#32 := by decide
    have hf3 : V2.finPart (V2_2.astraX 3) = 0#32 := by decide
    have hfo : V2.finPart 0#32 = 0#32 := by decide
    have hD : V2.refDepthD 4 = 15 := by decide
    unfold V2.absSum at hov
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hfo, hD,
      toReal32_zero, toReal32_maxFinite, toReal32_negOne, abs_zero, abs_neg, abs_one, zero_add,
      add_zero, u32_eq, ovfThreshold32] at hov
    rw [abs_of_pos (by positivity)] at hov
    norm_num at hov
  · intro _ hall
    exfalso
    rcases hall.2 2 (by norm_num) with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · have : toReal32 (V2_2.astraX 2) = -1 := toReal32_negOne
      rw [this] at h; norm_num at h
  · intro hq; exact absurd hq hnoNeg

/-! ## The v2.2 clause implies v2.1's sign-of-`∞` clauses 6, 7, 8 -/

theorem abs_oppFinPart_le (inf a : BitVec 32) :
    |toReal32 (V2_2.oppFinPart inf a)| ≤ |toReal32 (V2.finPart a)| := by
  unfold V2_2.oppFinPart V2.finPart
  split
  · rename_i h; simp [h.1]
  · rw [toReal32_zero, abs_zero]; exact abs_nonneg _

/-- An input that is `inf`, or finite on `inf`'s side of zero, has opposite-sign part `0`. -/
theorem toReal32_oppFinPart_eq_zero (inf a : BitVec 32)
    (h : a = inf ∨ (IsFinite32 a ∧ 0 ≤ sgnR (sign32 inf) * toReal32 a)) :
    toReal32 (V2_2.oppFinPart inf a) = 0 := by
  unfold V2_2.oppFinPart
  split
  · rename_i hs
    rcases h with rfl | ⟨-, h⟩
    · exact absurd rfl hs.2
    · have h2 := sgnR_sign_mul_toReal32_nonneg a
      have hs' : sign32 a = !sign32 inf := by
        cases ha : sign32 a <;> cases hi : sign32 inf <;> simp_all
      rw [hs'] at h2
      cases hi : sign32 inf <;> simp only [hi, sgnR, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false] at h h2 <;> linarith
  · exact toReal32_zero

theorem sum_opp_eq_zero (inf o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32)
    (h : V2.AllInputs o n x (fun a => a = inf ∨ (IsFinite32 a ∧ 0 ≤ sgnR (sign32 inf) * toReal32 a))) :
    |toReal32 (V2_2.oppFinPart inf o)| + V2.absSum n (fun i => V2_2.oppFinPart inf (x i)) = 0 := by
  rw [toReal32_oppFinPart_eq_zero inf o h.1, abs_zero, zero_add]
  exact Finset.sum_eq_zero fun i hi => by
    rw [toReal32_oppFinPart_eq_zero inf _ (h.2 i (Finset.mem_range.mp hi)), abs_zero]

theorem ovfThreshold32_pos : (0 : ℝ) < ovfThreshold32 := by
  unfold ovfThreshold32; norm_num

/-- **The v2.2 clause implies v2.1's clauses 6, 7 and 8** (so v2.2's extra clause alone already
covers every sign-of-`∞` case of v2.1). -/
theorem infSignPost_imp_V2_1_clauses {o : BitVec 32} {n : ℕ} {x : ℕ → BitVec 32} {r : BitVec 32}
    (h : V2_2.InfSignPost o n x r) :
    (∀ inf : BitVec 32, IsInf32 inf → V2.AnyInput o n x (· = inf) →
      V2.AllInputs o n x (fun a => IsFinite32 a ∨ a = inf) →
      (1 + u32) ^ V2.refDepthD n * (|toReal32 (V2.finPart o)| + V2.absSum n (fun i => V2.finPart (x i))) <
        ovfThreshold32 → r = inf) ∧
    (V2.AnyInput o n x (· = V2.posInf32) →
      V2.AllInputs o n x (fun a => a = V2.posInf32 ∨ (IsFinite32 a ∧ 0 ≤ toReal32 a)) → r = V2.posInf32) ∧
    (V2.AnyInput o n x (· = V2.negInf32) →
      V2.AllInputs o n x (fun a => a = V2.negInf32 ∨ (IsFinite32 a ∧ toReal32 a ≤ 0)) → r = V2.negInf32) := by
  have hpow : 0 ≤ (1 + u32) ^ V2.refDepthD n := pow_nonneg (by rw [u32_eq]; positivity) _
  refine ⟨fun inf hinf hany hall hov => h inf hinf hany hall (lt_of_le_of_lt ?_ hov), ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hpow
    exact add_le_add (abs_oppFinPart_le inf o)
      (Finset.sum_le_sum fun i _ => abs_oppFinPart_le inf (x i))
  · intro hany hall
    have hall' : V2.AllInputs o n x (fun a => a = V2.posInf32 ∨
        (IsFinite32 a ∧ 0 ≤ sgnR (sign32 V2.posInf32) * toReal32 a)) :=
      allInputs_mono (fun a ha => ha.imp id fun ⟨hf, h0⟩ => ⟨hf, by
        rw [show sign32 V2.posInf32 = false by decide]; simpa [sgnR] using h0⟩) hall
    refine h _ isInf32_7F800000 hany (allInputs_mono (fun a ha => ha.elim Or.inr fun h => Or.inl h.1) hall) ?_
    rw [sum_opp_eq_zero _ o n x hall', mul_zero]; exact ovfThreshold32_pos
  · intro hany hall
    have hall' : V2.AllInputs o n x (fun a => a = V2.negInf32 ∨
        (IsFinite32 a ∧ 0 ≤ sgnR (sign32 V2.negInf32) * toReal32 a)) :=
      allInputs_mono (fun a ha => ha.imp id fun ⟨hf, h0⟩ => ⟨hf, by
        rw [show sign32 V2.negInf32 = true by decide]; simp [sgnR]; linarith⟩) hall
    refine h _ isInf32_FF800000 hany (allInputs_mono (fun a ha => ha.elim Or.inr fun h => Or.inl h.1) hall) ?_
    rw [sum_opp_eq_zero _ o n x hall', mul_zero]; exact ovfThreshold32_pos

end FPLean.TorchSum
