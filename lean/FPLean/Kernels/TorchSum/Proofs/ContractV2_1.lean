import FPLean.Kernels.TorchSum.Proofs.SpecialV2_1
import FPLean.Kernels.TorchSum.Proofs.BinaryV2
import FPLean.Kernels.TorchSum.T1V2Default

/-!
# Draft contract v2.1: model-level proof, v2.1 ⇒ v2, and T1 ⇒ binary contract v2.1

* **Model contract v2.1** (`torchSumContractV2_1_neonWheel`):
  `V2_1.TorchSumContractV2_1 (torchSum .neonWheel)`; per call, `accSum_sumPostV2_1` gives
  `V2_1.SumPostV2_1 o n x (accSum v o n x)` for every initial `o` and `n ≥ 1`.
* **v2.1 is at least as strong as v2** (`sumPost_of_V2_1`, `torchSumContractV2_of_V2_1`,
  `fpsrPost_of_V2_1`, `visContractV2_of_V2_1`): every v2.1 post, model contract and binary contract
  implies the v2 one.
* **T1 ⇒ binary contract v2.1** (`visContractV2_1_of_visT1V2`): the bit-exact T1 statement of v2
  (`T1V2.lean`) implies the binary contract v2.1, so v2.1 at the binary level costs Phase 2 nothing
  beyond T1. The binary contract itself is unproved (as for v2).
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas AsmCore Arm64

attribute [local irreducible] ovfThreshold32

theorem allInputs_mono {P Q : BitVec 32 → Prop} {o : BitVec 32} {n : ℕ} {x : ℕ → BitVec 32}
    (hPQ : ∀ a, P a → Q a) (h : V2.AllInputs o n x P) : V2.AllInputs o n x Q :=
  ⟨hPQ _ h.1, fun i hi => hPQ _ (h.2 i hi)⟩

theorem sameSide_false_of {a : BitVec 32} (h : a = V2.posInf32 ∨ (IsFinite32 a ∧ 0 ≤ toReal32 a)) :
    SameSide false a := by
  rcases h with h | ⟨hf, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, fun _ => h, fun h' => absurd h' (by decide)⟩

theorem sameSide_true_of {a : BitVec 32} (h : a = V2.negInf32 ∨ (IsFinite32 a ∧ toReal32 a ≤ 0)) :
    SameSide true a := by
  rcases h with h | ⟨hf, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, fun h' => absurd h' (by decide), fun _ => h⟩

/-! ## One call -/

section Call
variable (v : Variant) (hv : v.IsNeonFamily) {n : ℕ} (hn : n ≠ 0) (o : BitVec 32) (x : ℕ → BitVec 32)
include hv hn

/-- All signed zeros give `+0`, for either sign of `o`. -/
theorem accSum_zero_V2_1 (h : V2.AllInputs o n x IsZero32) : accSum v o n x = 0#32 := by
  have hz : (innerTree v n).eval x = 0#32 := eval_posZ x _ (innerTree_posZ v hv hn) fun i hi =>
    h.2 i (List.mem_range.mp ((innerTree_perm v hv hn).subset hi))
  rw [accSum_eq_fadd, hz]
  exact fadd32_posZero_right h.1 isZero32_zero sign32_zero

theorem accSum_sameSide (s : Bool) (h : V2.AllInputs o n x (SameSide s)) :
    SameSide s (accSum v o n x) := by
  rw [accSum_eq_fadd]
  exact fadd32_sameSide h.1 (eval_sameSide s x _ fun i hi =>
    h.2 i (List.mem_range.mp ((innerTree_perm v hv hn).subset hi)))

/-- Some input is `infOf s`, every input is on side `s`: the result is `infOf s`. -/
theorem accSum_infOf (s : Bool) (hany : V2.AnyInput o n x (· = infOf s))
    (hall : V2.AllInputs o n x (SameSide s)) : accSum v o n x = infOf s := by
  refine eq_infOf_of_sameSide (accSum_sameSide v hv hn o x s hall) (accSum_nonfinite v hv hn o x ?_)
  rcases hany with h | ⟨i, hi, h⟩
  · exact Or.inl (by rw [h]; exact not_isFinite_of_isInf (isInf32_infOf s))
  · exact Or.inr ⟨i, hi, by rw [h]; exact not_isFinite_of_isInf (isInf32_infOf s)⟩

theorem accSum_specialV2_1 : V2_1.SpecialPostV2_1 o n x (accSum v o n x) :=
  ⟨accSum_zero_V2_1 v hv hn o x, accSum_nan v hv hn o x, accSum_quiet v o x,
    accSum_nonfinite v hv hn o x, accSum_posNeg v hv hn o x,
    fun inf hinf hany hall hov => accSum_inf v hv hn o x inf hinf hany hall hov,
    fun hany hall => accSum_infOf v hv hn o x false hany (allInputs_mono (fun _ => sameSide_false_of) hall),
    fun hany hall => accSum_infOf v hv hn o x true hany (allInputs_mono (fun _ => sameSide_true_of) hall)⟩

/-- **One call satisfies the v2.1 post**, for every initial `o` and `n ≥ 1`. -/
theorem accSum_sumPostV2_1 : V2_1.SumPostV2_1 o n x (accSum v o n x) :=
  ⟨(accSum_sumPost v hv hn o x).1, (accSum_sumPost v hv hn o x).2.1,
    (accSum_sumPost v hv hn o x).2.2.1, accSum_specialV2_1 v hv hn o x⟩

end Call

/-! ## The model-level contract v2.1 -/

theorem sumPostV2_1_empty (x : ℕ → BitVec 32) : V2_1.SumPostV2_1 0#32 0 x 0#32 := by
  obtain ⟨h1, h2, h3, ⟨-, s2, s3, s4, s5, s6⟩⟩ := sumPost_empty x
  have hp : ¬ V2.AnyInput 0#32 0 x (· = V2.posInf32) := by
    rintro (h | ⟨i, hi, _⟩)
    · exact absurd h (by decide)
    · exact absurd hi (Nat.not_lt_zero _)
  have hq : ¬ V2.AnyInput 0#32 0 x (· = V2.negInf32) := by
    rintro (h | ⟨i, hi, _⟩)
    · exact absurd h (by decide)
    · exact absurd hi (Nat.not_lt_zero _)
  exact ⟨h1, h2, h3, fun _ => rfl, s2, s3, s4, s5, s6, fun h => absurd h hp, fun h => absurd h hq⟩

theorem torchSumContractV2_1 (v : Variant) (hv : v.IsNeonFamily) :
    V2_1.TorchSumContractV2_1 (torchSum v) := by
  refine ⟨fun x => rfl, fun n x => ?_⟩
  by_cases hn : n = 0
  · subst hn; exact sumPostV2_1_empty x
  · rw [torchSum_eq_accSum v hn]; exact accSum_sumPostV2_1 v hv hn 0#32 x

/-- **Model-level contract v2.1 for the wheel's operand order.** -/
theorem torchSumContractV2_1_neonWheel : V2_1.TorchSumContractV2_1 (torchSum .neonWheel) :=
  torchSumContractV2_1 _ neonWheel_isNeonFamily

/-! ## v2.1 ⇒ v2 -/

theorem specialPost_of_V2_1 {o : BitVec 32} {n : ℕ} {x : ℕ → BitVec 32} {r : BitVec 32}
    (h : V2_1.SpecialPostV2_1 o n x r) : V2.SpecialPost o n x r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h
  exact ⟨fun hz => ⟨by rw [h1 hz]; exact isZero32_zero, fun _ => h1 hz⟩, h2, h3, h4, h5, h6⟩

/-- **The v2.1 post implies the v2 post.** -/
theorem sumPost_of_V2_1 {o : BitVec 32} {n : ℕ} {x : ℕ → BitVec 32} {r : BitVec 32}
    (h : V2_1.SumPostV2_1 o n x r) : V2.SumPost o n x r :=
  ⟨h.1, h.2.1, h.2.2.1, specialPost_of_V2_1 h.2.2.2⟩

/-- **Model contract v2.1 implies model contract v2**, for any function. -/
theorem torchSumContractV2_of_V2_1 (f : ℕ → (ℕ → BitVec 32) → BitVec 32)
    (h : V2_1.TorchSumContractV2_1 f) : V2.TorchSumContractV2 f :=
  ⟨h.1, fun n x => sumPost_of_V2_1 (h.2 n x)⟩

theorem not_mask_v2 : ~~~V2.fpsrExcMask = ~~~V2_1.fpsrExcMask &&& ~~~fpsrUFC := by
  unfold V2_1.fpsrExcMask V2.fpsrExcMask; decide

/-- The v2.1 FPSR policy implies v2's. -/
theorem fpsrPost_of_V2_1 {s0 sf : State} (h : V2_1.FpsrPost s0 sf) : V2.FpsrPost s0 sf := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, ?_, he⟩
  rw [not_mask_v2, ← BitVec.and_assoc, hf, BitVec.zero_and]

/-- **Binary contract v2.1 implies binary contract v2** (any entry invariant and frame). -/
theorem visContractV2_of_V2_1 {ei : State → Prop} {sn : ℕ} {code : List (BitVec 8)}
    (h : V2_1.VisContractWith ei sn code) : V2.VisContractWith ei sn code := by
  intro xs o entry hal hfit
  exact subroutineOkExt_mono (spec := V2.visSpec sn xs o (V2_1.visContractPost xs o))
    (spec' := V2.visSpec sn xs o (V2.visContractPost xs o)) (fun _ h => h) (fun _ h => h)
    (fun _ _ _ h => h) (fun a s0 sf => visPost_mono (sn := sn) (xs := xs)
      (fun _ _ _ hq => ⟨sumPost_of_V2_1 hq.1, fpsrPost_of_V2_1 hq.2⟩) a s0 sf)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (h xs o entry hal hfit)

theorem visContractV2_SVE128_of_V2_1 (code : List (BitVec 8)) (h : V2_1.VisContractV2_1_SVE128 code) :
    V2.VisContractV2_SVE128 code := visContractV2_of_V2_1 h

theorem visContractV2_DEFAULT_of_V2_1 (code : List (BitVec 8))
    (h : V2_1.VisContractV2_1_DEFAULT code) : V2.VisContractV2_DEFAULT code := visContractV2_of_V2_1 h

/-! ## T1 ⇒ binary contract v2.1 -/

theorem visT1PostV2_imp_V2_1 {xs : List (BitVec 32)} {o : BitVec 32} {s0 sf : State} {r : BitVec 32}
    (hn : xs.length ≠ 0) (h : visT1PostV2 xs o s0 sf r) : V2_1.visContractPost xs o s0 sf r := by
  obtain ⟨hr, hf⟩ := h
  subst hr
  exact ⟨accSum_sumPostV2_1 _ neonWheel_isNeonFamily hn o _, ⟨_, accFlags_justV2_1 _ _ _ _, hf⟩⟩

/-- **T1 (v2 shape) ⇒ binary contract v2.1**, any entry invariant and frame size. -/
theorem visContractV2_1_of_visT1V2 {ei : State → Prop} {sn : ℕ} {code : List (BitVec 8)}
    (h : VisT1V2With ei sn code) : V2_1.VisContractWith ei sn code := by
  intro xs o entry hal hfit
  by_cases hn : 4 ≤ xs.length
  · have hn0 : xs.length ≠ 0 := by omega
    exact subroutineOkExt_mono (spec := V2.visSpec sn xs o (visT1PostV2 xs o))
      (spec' := V2.visSpec sn xs o (V2_1.visContractPost xs o)) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ h => h) (fun a s0 sf => visPost_mono (sn := sn) (xs := xs) (Q := visT1PostV2 xs o)
        (Q' := V2_1.visContractPost xs o) (fun _ _ _ => visT1PostV2_imp_V2_1 hn0) a s0 sf)
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (h xs o entry hal hfit)
  · exact visSpec_vacuous hn

theorem visContractV2_1_SVE128_of_visT1V2 (code : List (BitVec 8)) (h : VisT1V2_SVE128 code) :
    V2_1.VisContractV2_1_SVE128 code := visContractV2_1_of_visT1V2 h

theorem visContractV2_1_DEFAULT_of_visT1V2 (code : List (BitVec 8)) (h : VisT1V2_DEFAULT code) :
    V2_1.VisContractV2_1_DEFAULT code := visContractV2_1_of_visT1V2 h

end FPLean.TorchSum
