import FPLean.Kernels.TorchSum.Proofs.ContractV2
import FPLean.Kernels.TorchSum.T1V2Default

/-!
# Binary level of contract v2: T1 ⇒ contract, and v2 ⇒ v1

Nothing here executes the binary. These are statement-level facts about the trusted judgment
`FPLean.Trusted.subroutineOkExt`:

* `subroutineOkExt_mono`: the judgment is monotone (weaker code/entry hypotheses, weaker
  precondition, stronger-to-weaker postconditions);
* `visContractV2_of_visT1V2`: **the bit-exact T1 statement (v2 shape) implies the binary contract v2**,
  for any entry invariant and frame size; so `VisT1V2_SVE128 code → V2.VisContractV2_SVE128 code` and
  `VisT1V2_DEFAULT code → V2.VisContractV2_DEFAULT code`. Inputs:
  the model theorem `accSum_sumPost` and the flags lemma `accFlags_just`;
* `visContract_of_visContractV2`: the v2 SVE128 binary contract implies v1's `VisContract`
  (v2 does not weaken v1 at the binary level).
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas AsmCore Arm64

attribute [local irreducible] ovfThreshold32

/-! ## Monotonicity of the judgment -/

theorem stepReachesExt_mono {P Q : State → Prop} (hPQ : ∀ s, P s → Q s) {s : State}
    (h : FPLean.Trusted.StepReachesExt Program.pureMem P s) :
    FPLean.Trusted.StepReachesExt Program.pureMem Q s := by
  induction h with
  | here hd => exact .here (hPQ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem satisfies_sepConj_mono {P P' R : Specs.Dsl.SepProp} {m : Memory}
    (hP : ∀ h, P.holds h → P'.holds h)
    (h : Specs.Dsl.SepProp.Satisfies (Specs.Dsl.SepProp.sepConj P R) m) :
    Specs.Dsl.SepProp.Satisfies (Specs.Dsl.SepProp.sepConj P' R) m := by
  obtain ⟨H, ⟨h1, h2, hd, hu, hp, hr⟩, hm⟩ := h
  exact ⟨H, ⟨h1, h2, hd, hu, hP _ hp, hr⟩, hm⟩

/-- **Monotonicity of `subroutineOkExt`.** -/
theorem subroutineOkExt_mono {α : Type} {cl cl' : Memory → Prop} {entry : BitVec 64}
    {ei ei' : State → Prop} {spec spec' : Specs.Dsl.Spec α}
    (hcl : ∀ m, cl' m → cl m) (hei : ∀ s, ei' s → ei s)
    (hpre : ∀ a s0 h, (spec'.pre a s0).holds h → (spec.pre a s0).holds h)
    (hpost : ∀ a s0 sf h, (spec.post a s0 sf).holds h → (spec'.post a s0 sf).holds h)
    (hpan : ∀ a s0 sf h, (spec.onPanic a s0 sf).holds h → (spec'.onPanic a s0 sf).holds h)
    (hexit : ∀ a c s0 sf h, (spec.onExit a c s0 sf).holds h → (spec'.onExit a c s0 sf).holds h)
    (hoom : ∀ a s0 sf h, (spec.onOom a s0 sf).holds h → (spec'.onOom a s0 sf).holds h)
    (h : FPLean.Trusted.subroutineOkExt cl entry spec ei) :
    FPLean.Trusted.subroutineOkExt cl' entry spec' ei' := by
  intro a R s0 hE hW hI hC hS
  refine stepReachesExt_mono (fun sf hd => ?_)
    (h a R s0 hE hW (hei _ hI) (hcl _ hC) (satisfies_sepConj_mono (hpre a s0) hS))
  rcases hd with ⟨hret, hcc, hp⟩ | ⟨hst, hp⟩ | ⟨c, hst, hp⟩ | ⟨hst, hp⟩
  · exact Or.inl ⟨hret, hcc, satisfies_sepConj_mono (hpost a s0 sf) hp⟩
  · exact Or.inr (Or.inl ⟨hst, satisfies_sepConj_mono (hpan a s0 sf) hp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hst, satisfies_sepConj_mono (hexit a c s0 sf) hp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hst, satisfies_sepConj_mono (hoom a s0 sf) hp⟩))

/-! ## The v2 spec shape -/

/-- The precondition forces `4 ≤ n`; for other `n` the judgment holds vacuously. -/
theorem visSpec_vacuous {Q : State → State → BitVec 32 → Prop} {cl : Memory → Prop}
    {entry : BitVec 64} {ei : State → Prop} {sn : ℕ} {xs : List (BitVec 32)} {o : BitVec 32}
    (hn : ¬ 4 ≤ xs.length) : FPLean.Trusted.subroutineOkExt cl entry (V2.visSpec sn xs o Q) ei := by
  intro a R s0 _ _ _ _ hS
  obtain ⟨_, ⟨_, _, _, _, ⟨_, _, _, _, ⟨_, hP⟩, _⟩, _⟩, _⟩ := hS
  exact absurd hP.2.2.2.1 hn

theorem visPost_mono {sn : ℕ} {xs : List (BitVec 32)} {Q Q' : State → State → BitVec 32 → Prop}
    (hQ : ∀ s0 sf r, Q s0 sf r → Q' s0 sf r) (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 sf : State)
    (h : Specs.Dsl.Heap) :
    (V2.visPost sn xs Q a s0 sf).holds h → (V2.visPost sn xs Q' a s0 sf).holds h := by
  rintro ⟨r, h1, h2, hd, hu, ⟨he, hq⟩, hrest⟩
  exact ⟨r, h1, h2, hd, hu, ⟨he, hQ _ _ _ hq⟩, hrest⟩

/-- The T1 exit predicate implies the contract exit predicate (`n ≥ 1`). -/
theorem visT1PostV2_imp {xs : List (BitVec 32)} {o : BitVec 32} {s0 sf : State} {r : BitVec 32}
    (hn : xs.length ≠ 0) (h : visT1PostV2 xs o s0 sf r) : V2.visContractPost xs o s0 sf r := by
  obtain ⟨hr, hf⟩ := h
  subst hr
  exact ⟨accSum_sumPost _ neonWheel_isNeonFamily hn o _, ⟨_, accFlags_just _ _ _ _, hf⟩⟩

/-- **T1 (v2 shape) ⇒ binary contract v2**, any entry invariant and frame size. -/
theorem visContractV2_of_visT1V2 {ei : State → Prop} {sn : ℕ} {code : List (BitVec 8)}
    (h : VisT1V2With ei sn code) : V2.VisContractWith ei sn code := by
  intro xs o entry hal hfit
  by_cases hn : 4 ≤ xs.length
  · have hn0 : xs.length ≠ 0 := by omega
    exact subroutineOkExt_mono (spec := V2.visSpec sn xs o (visT1PostV2 xs o))
      (spec' := V2.visSpec sn xs o (V2.visContractPost xs o)) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ h => h) (fun a s0 sf => visPost_mono (sn := sn) (xs := xs) (Q := visT1PostV2 xs o)
        (Q' := V2.visContractPost xs o) (fun _ _ _ => visT1PostV2_imp hn0) a s0 sf)
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (h xs o entry hal hfit)
  · exact visSpec_vacuous hn

theorem visContractV2_SVE128_of_visT1V2 (code : List (BitVec 8)) (h : VisT1V2_SVE128 code) :
    V2.VisContractV2_SVE128 code := visContractV2_of_visT1V2 h

theorem visContractV2_DEFAULT_of_visT1V2 (code : List (BitVec 8)) (h : VisT1V2_DEFAULT code) :
    V2.VisContractV2_DEFAULT code := visContractV2_of_visT1V2 h

/-! ## v2 ⇒ v1 at the binary level -/

theorem xsFun_v2 (xs : List (BitVec 32)) : V2.xsFun xs = xsFun xs := rfl

theorem visContractPost_of_V2 {xs : List (BitVec 32)} {s0 sf : State} {r : BitVec 32}
    (hadm : Admissible xs.length (xsFun xs)) (h : V2.visContractPost xs 0#32 s0 sf r) :
    visContractPost xs s0 sf r := by
  obtain ⟨hpost, ⟨f, -, hf⟩⟩ := h
  have hadm' : V2.AdmissibleFor (V2.refDepthD xs.length) 0#32 xs.length (V2.xsFun xs) :=
    ⟨⟨GenericInf.isFinite32_zero, hadm.1⟩, by
      simpa [toReal32_zero, absSum_v2, refDepthD_eq_depthD, xsFun_v2] using hadm.2⟩
  obtain ⟨hfin, hb⟩ := hpost.1 hadm'
  refine ⟨hfin, ?_, ⟨f, hf⟩⟩
  simpa [toReal32_zero, realSum_v2, absSum_v2, refDepthD_eq_depthD, xsFun_v2] using hb

/-- **v2 does not weaken v1 (binary level)**: the SVE128 contract v2 implies v1's `VisContract`
(v1 is the special case `*out = +0`, admissible inputs, with v1's weaker FPSR clause). -/
theorem visContract_of_visContractV2 (code : List (BitVec 8)) (h : V2.VisContractV2_SVE128 code) :
    VisContract code := by
  intro xs entry hadm hal hfit
  exact subroutineOkExt_mono (spec := V2.visSpec V2.visStackSVE128 xs 0#32 (V2.visContractPost xs 0#32))
    (spec' := visSpec xs (visContractPost xs)) (fun _ h => h) (fun _ h => h) (fun _ _ _ h => h)
    (fun a s0 sf => by
      rintro hh ⟨r, h1, h2, hd, hu, ⟨he, hq⟩, hrest⟩
      exact ⟨r, h1, h2, hd, hu, ⟨he, visContractPost_of_V2 hadm hq⟩, hrest⟩)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (h xs 0#32 entry hal hfit)

end FPLean.TorchSum
