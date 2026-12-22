import FPLean.Skeleton.SpecTrusted
import FPLean.Skeleton.Proof
import ProofLib.Logic.DslBridge
import FPLean.Skeleton.SpecTrustedV1

/-!
# From `AbiCallOk` to the trusted `Specs.Dsl.subroutine_ok` (proofs of `SumT1Trusted`,
`SkeletonSumTrusted`)

Uses ProofLib's adequacy bridge `AtomSep.DslBridge.abiCallOk_to_subroutine_ok` (instantiated with
`onExit = fun _ => False`). Code context: `CodeAt sumCodeBytes entry m` gives
`memPool m (addrRangeDom entry 28) = codeAt entry bytes ∗ …` (`memPool_range_rx`), hence
`CodeAtomLoaded sumAtom pl` for the placement `pl` that puts the atom at `entry`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Skeleton

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.DslBridge
open FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- The trusted statement's code bytes are the proof's code atom bytes (`include_bytes%` of
`kernels/spike_sum/sum.o`). -/
theorem sumCodeBytes_eq : sumCodeBytes = sumAtom.bytes := sumAtom_bytes.symm

/-- Placement of the `sum` atom at `entry`. -/
def plAt (entry : BitVec 64) : LinkPlacement := { atomAddr := fun _ => entry }

theorem dsl_union_empty_left (h : Specs.Dsl.Heap) : Specs.Dsl.Heap.empty.union h = h := by
  cases h; rfl

theorem dsl_disjoint_empty_left (h : Specs.Dsl.Heap) : Specs.Dsl.Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hc => by
     rcases hc with ⟨ha, _⟩ | ⟨_, hf⟩
     · dsimp only [Specs.Dsl.Heap.empty] at ha; cases ha
     · dsimp only [Specs.Dsl.Heap.empty] at hf; cases hf⟩

theorem ofState_x0 (s : State) : (MachineRegs.ofState s).x0 = s.readReg64 .x0 := rfl
theorem ofState_x1 (s : State) : (MachineRegs.ofState s).x1 = s.readReg64 .x1 := rfl
theorem ofState_v0 (s : State) : (MachineRegs.ofState s).simd.v0 = s.readVReg128 0#5 := rfl
theorem ofState_fpsr (s : State) : (MachineRegs.ofState s).fpsr = s.fpsr := rfl

/-- `sum`'s ProofLib contract with a general pure post `φ` (buffer owned `.full`). -/
def absSpec (xs : List (BitVec 32)) (x : BitVec 64) (φ : MachineRegs → MachineRegs → Prop) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = x ∧ rb.x1 = BitVec.ofNat 64 xs.length ∧ x.toNat + 4 * xs.length ≤ 2 ^ 64⌝ ∗
      ptsTo x .full (floatBytes xs)
  post := fun rb rb' => ⌜φ rb rb'⌝ ∗ ptsTo x .full (floatBytes xs)

theorem codeAtomLoaded_of_codeAt (entry : BitVec 64) (hE : EntryOk entry) (m : Memory)
    (hc : CodeAt sumCodeBytes entry m) :
    memPool m (addrRangeDom entry 28) ⊢ |==> CodeAtomLoaded sumAtom (plAt entry) := by
  have hlen : sumCodeBytes.length = 28 := rfl
  rw [← hlen, memPool_range_rx m entry sumCodeBytes (by rw [hlen]; decide) hc]
  refine Entails.trans (sepConj_elim_left _ _) (Entails.trans ?_ (bupd_intro _))
  refine Entails.trans ?_ (sepExists_intro _ sumCodeBytes)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  obtain ⟨h4, h48⟩ := hE
  rw [sumCodeBytes_eq]
  simp only [codeAtomRealizesSlice, plAt, Bool.and_eq_true, beq_iff_eq]
  have hl : sumAtom.bytes.length = 28 := rfl
  have ha : sumAtom.align.max 4 = 4 := rfl
  rw [hl, ha]
  refine ⟨⟨⟨⟨⟨rfl, trivial⟩, h4⟩, by simpa using h48⟩, rfl⟩, rfl⟩

theorem frozen_of_codeAt (entry : BitVec 64) (m : Memory) (hc : CodeAt sumCodeBytes entry m) :
    ∀ a, addrRangeDom entry 28 a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have hlen : sumCodeBytes.length = 28 := rfl
  obtain ⟨hp, hl, _⟩ := hc (a - entry).toNat (by rw [hlen]; exact ha)
  have e : entry + BitVec.ofNat 64 (a - entry).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [e] at hp hl
  exact ⟨Or.inl hp, hl⟩

/-- Generic bridge: an `AbiCallOk` contract for the `sum` atom with pure post `φ` gives the trusted
`subroutine_ok` with any pure post `Q` implied by `φ`. -/
theorem subroutine_ok_of_abi (xs : List (BitVec 32)) (entry : BitVec 64) (hE : EntryOk entry)
    (φ : MachineRegs → MachineRegs → Prop) (Q : State → State → Prop)
    (hφQ : ∀ s0 sf, φ (MachineRegs.ofState s0) (MachineRegs.ofState sf) → Q s0 sf)
    (habi : ∀ x, AbiCallOk (fun _ => False) entry (CodeAtomLoaded sumAtom (plAt entry))
      (absSpec xs x φ)) :
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs Q) := by
  refine abiCallOk_to_subroutine_ok (frozenDom := addrRangeDom entry 28)
    (fun m hc => frozen_of_codeAt entry m hc) (fun m hc => codeAtomLoaded_of_codeAt entry hE m hc) ?_
  intro x s0 h_pre _haapcs hwf _hcode hpre_dsl hm_pre
  obtain ⟨h1, h2, hd, rfl, ⟨rfl, hφpre⟩, hpts⟩ := hpre_dsl
  have hsig_s0 : SigStateInvState s0 :=
    ⟨hwf.2.1.1, hwf.2.1.2, by
      have hr := hwf.2.2
      cases hrl : s0.os.rlimits with
      | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl⟩
  have hlenb : (floatBytes xs).length ≤ 2 ^ 64 := by
    rw [floatBytes_length]; omega
  have hex : GroundHoldsExactBupd (toGroundHeap (Specs.Dsl.Heap.empty.union h2))
      (StackBelow s0.sp 0 ∗ (absSpec xs x φ).pre (MachineRegs.ofState s0)) := by
    rw [toGroundHeap_union, toGroundHeap_empty]
    refine (GroundHoldsExactBupd.sep (gh_disjoint_empty_left _)
      (GroundHoldsExactBupd.pure hφpre) (dsl_pointsToBytes_to_exact hlenb hpts)).entails ?_
    rw [stackBelow_zero, emp_sepConj]
    exact Entails.rfl
  obtain ⟨P', hP', hat⟩ := GroundHoldsExactBupd.to_holdsAt_bupd hwf.1 hsig_s0
    ((toGroundHeap_matches_iff _ _).mpr hm_pre) hex
  refine ⟨0, absSpec xs x φ, P', Nat.le_refl _, habi x, hat, hP', fun _ => by dsimp only [absSpec]; infer_instance, ?_⟩
  intro sf h_post _hpc _hrun _hcs hpost_at
  have hpost' : GroundHoldsAt sf h_post
      (⌜φ (MachineRegs.ofState s0) (MachineRegs.ofState sf)⌝ ∗ (ptsTo x .full (floatBytes xs) ∗ emp)) :=
    hpost_at.entails (by rw [stackBelow_zero, emp_sepConj, sepConj_emp]; exact Entails.rfl)
  obtain ⟨hφ, hrest⟩ := GroundHoldsAt.pure_sep_elim hpost'
  obtain ⟨g1, g2, _, hsub, hpts', _⟩ := peel_ptsTo_full_to_pointsToBytes hrest
  refine ⟨g1, GroundHeap.sub_trans (gh_sub_union_left _ _) hsub, ?_⟩
  exact ⟨Specs.Dsl.Heap.empty, g1, dsl_disjoint_empty_left g1, (dsl_union_empty_left g1).symm,
    ⟨rfl, hφQ s0 sf hφ⟩, hpts'⟩

/-- **T1 in trusted vocabulary**, from `sum_T1`. -/
theorem sum_T1_trusted : SumT1Trusted := by
  intro xs entry hE
  refine subroutine_ok_of_abi xs entry hE
    (fun rb rb' => rb'.simd.v0 = (sumModel xs).zeroExtend 128 ∧ rb'.fpsr = rb.fpsr ||| sumFlags xs)
    (sumT1Post xs) (fun s0 sf h => h) ?_
  intro x
  exact sum_T1 (fun _ => False) (plAt entry) xs x .full

/-- **Walking skeleton in trusted vocabulary**, from `skeleton_sum`. -/
theorem skeleton_sum_trusted : SkeletonSumTrusted := by
  intro xs entry hadm hE
  refine subroutine_ok_of_abi xs entry hE
    (fun rb rb' => ∃ r : BitVec 32, rb'.simd.v0 = r.zeroExtend 128 ∧ SumAccurate xs r ∧
      rb'.fpsr = rb.fpsr ||| sumFlags xs)
    (sumRealPost xs) (fun s0 sf h => h) ?_
  intro x
  exact skeleton_sum (fun _ => False) (plAt entry) xs x .full hadm

end FPLean.Skeleton
