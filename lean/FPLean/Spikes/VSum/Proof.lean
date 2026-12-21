import FPLean.Spikes.VSum.Segments
import FPLean.Spikes.VSum.Glue
import ProofLib.Logic.DslBridge

/-!
# Proof of `VSumT1` (statement in `FPLean.Spikes.VSum.Spec`), route (a): segment-and-glue

1. Segment A (`vsum_segA`, ProofLib) is turned into `StepReachesExt` from the entry state with
   ProofLib's adequacy theorem `Reaches.ground_adequacy_stepReaches` and
   `stepReachesExt_of_stepReaches_running`.
2. `vsum_cont`, by induction on the number of remaining vector iterations, at a segment end:
   * returned: the trusted `SubroutineOutcome` holds (`here`);
   * at `+0x30` (iteration `j`): the fetched word is the vector `FADD` (from the code atom carried in
     the segment post), so `StepReachesExt.ext_step` executes the trusted `execFaddV4S`; ProofLib's
     ground resources transfer unchanged (`groundHoldsAt_congr`); the new register file is that of
     segment B's precondition (lane arithmetic: `faddV4S_chunk`); segment B (`vsum_segB`) is turned
     into `StepReachesExt` like segment A, and its ends are iteration `j + 1` or returned.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Spikes.VSum

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.DslBridge FPLean.Trusted
open FPLean.Spikes.Sum

/-- Placement of the `vsum` atom at `entry`. -/
def plAt (entry : BitVec 64) : LinkPlacement := { atomAddr := fun _ => entry }

theorem dsl_union_empty_left (h : Specs.Dsl.Heap) : Specs.Dsl.Heap.empty.union h = h := by
  cases h; rfl

theorem dsl_disjoint_empty_left (h : Specs.Dsl.Heap) : Specs.Dsl.Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hc => by
     rcases hc with ⟨ha, _⟩ | ⟨_, hf⟩
     · dsimp only [Specs.Dsl.Heap.empty] at ha; cases ha
     · dsimp only [Specs.Dsl.Heap.empty] at hf; cases hf⟩

/-! ## The vector `FADD` step on the loop registers -/

theorem faddV4S_chunk (xs : List (BitVec 32)) (a : Acc) (j : Nat) (h : 4 * j + 4 ≤ xs.length) :
    faddV4SResult a.toV (chunkV xs j) = (chunkStep xs a j).toV ∧
    ∀ f : BitVec 32, (f ||| a.flags) ||| faddV4SFlags a.toV (chunkV xs j) =
      f ||| (chunkStep xs a j).flags := by
  obtain ⟨h0, h1, h2, h3⟩ := lane32_toV a
  obtain ⟨c0, c1, c2, c3⟩ := lane32_chunk xs j h
  unfold chunkV
  refine ⟨?_, fun f => ?_⟩
  · simp only [faddV4SResult, h0, h1, h2, h3, c0, c1, c2, c3, fpAdd32F]
    rfl
  · simp only [faddV4SFlags, h0, h1, h2, h3, c0, c1, c2, c3, chunkStep, fpAdd32F, add32,
      BitVec.or_assoc]

/-! ## Code word at `+0x30`, from the code atom carried through the segments -/

theorem fetch_fadd_of_holds {entry : BitVec 64} (hE : EntryOk entry) {t : State} {h : GroundHeap}
    {P : SepProp} (hgh : GroundHoldsAt t h (CodeAtomLoaded vsumAtom (plAt entry) ∗ P)) :
    fetchWord t.mem (entry + 0x30#64) = some 0x4e21d400#32 := by
  have h1 := hgh.entails (sepConj_elim_left _ _)
  unfold CodeAtomLoaded at h1
  obtain ⟨slice, h2⟩ := GroundHoldsAt.exists_elim h1
  obtain ⟨hreal, h3⟩ := GroundHoldsAt.pure_sep_elim h2
  obtain ⟨_, hcs⟩ := GroundHoldsAt.codeAt_sound h3
  obtain ⟨_, hlen, _, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hl : vsumAtom.bytes.length = 224 := rfl
  have hw := codeAtomRealizesSlice_noReloc (off := 48) hreal (by decide) (by rw [hl]; decide) rfl
  have hf := fetchWord_of_codeAt (code := slice) (entry := entry) (m := t.mem) 12 hE.1
    (by rw [hlen, hl]; decide) (by rw [hlen, hl]; have := hE.2; omega) hcs
  rw [show (4 * 12 : Nat) = 48 from rfl, hw] at hf
  exact hf

theorem decodeExt_fadd : decodeExt 0x4e21d400#32 = some (.faddV4S 1#5 0#5 0#5) := by decide

/-! ## Segment adequacy into `StepReachesExt` -/

/-- Segment ends, iteration `jn`: the adequacy shape over `VReg` and the resources `segRes`. -/
def Done (entry : BitVec 64) (xs : List (BitVec 32)) (x : BitVec 64) (rb0 : MachineRegs)
    (hF : GroundHeap) (jn : Nat) (sf : State) : Prop :=
  ∃ h_post : GroundHeap,
    sf.status = .Running ∧
    VReg (plAt entry) xs rb0 jn sf.pc (MachineRegs.ofState sf) ∧
    h_post.Disjoint hF ∧
    (h_post.union hF).Matches sf.mem ∧
    GroundHoldsAt sf h_post (segRes (plAt entry) xs x .full)

theorem seg_ext {entry : BitVec 64} {xs : List (BitVec 32)} {x : BitVec 64} {rb0 : MachineRegs}
    {hF h_pre : GroundHeap} {jn : Nat} {s : State} {pc : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx P_pre : SepProp}
    (hrun : s.status = .Running) (hpc : s.pc = pc)
    (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s)
    (hd : h_pre.Disjoint hF) (hm : (h_pre.union hF).Matches s.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false)
    (hctx : memPool s.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s h_pre P_pre)
    (hreach : Reaches (fun _ => False) pc (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre)
      (segPost (plAt entry) xs x .full rb0 jn)) :
    StepReachesExt Program.pureMem (Done entry xs x rb0 hF jn) s := by
  have h := Reaches.ground_adequacy_stepReaches (P_reg := VReg (plAt entry) xs rb0 jn)
    (R_post := fun _ _ => segRes (plAt entry) xs x .full)
    hrun hpc hva hsig hd hm hfrozen hctx hpre hreach
  exact stepReachesExt_of_stepReaches_running h (fun t ⟨_, hr, _⟩ => hr)

/-! ## Entry: code context from `CodeAt` (as `FPLean.Skeleton.Adequacy`) -/

theorem codeAtomLoaded_of_codeAt (entry : BitVec 64) (hE : EntryOk entry) (m : Memory)
    (hc : CodeAt vsumCodeBytes entry m) :
    memPool m (addrRangeDom entry 224) ⊢ |==> CodeAtomLoaded vsumAtom (plAt entry) := by
  have hlen : vsumCodeBytes.length = 224 := rfl
  rw [← hlen, memPool_range_rx m entry vsumCodeBytes (by rw [hlen]; decide) hc]
  refine Entails.trans (sepConj_elim_left _ _) (Entails.trans ?_ (bupd_intro _))
  refine Entails.trans ?_ (sepExists_intro _ vsumCodeBytes)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  obtain ⟨h4, h48⟩ := hE
  rw [← vsumAtom_bytes]
  simp only [codeAtomRealizesSlice, plAt, Bool.and_eq_true, beq_iff_eq]
  have hl : vsumAtom.bytes.length = 224 := rfl
  have ha : vsumAtom.align.max 4 = 4 := rfl
  rw [hl, ha]
  refine ⟨⟨⟨⟨⟨rfl, trivial⟩, h4⟩, by simpa using h48⟩, rfl⟩, rfl⟩

theorem frozen_of_codeAt (entry : BitVec 64) (m : Memory) (hc : CodeAt vsumCodeBytes entry m) :
    ∀ a, addrRangeDom entry 224 a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have hlen : vsumCodeBytes.length = 224 := rfl
  obtain ⟨hp, hl, _⟩ := hc (a - entry).toNat (by rw [hlen]; exact ha)
  have e : entry + BitVec.ofNat 64 (a - entry).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [e] at hp hl
  exact ⟨Or.inl hp, hl⟩

/-! ## Returned segment end ⇒ trusted outcome -/

theorem ret_outcome {entry : BitVec 64} {xs : List (BitVec 32)} {x : BitVec 64}
    {R : Specs.Dsl.SepProp} {s0 sf : State} {h_fr : Specs.Dsl.Heap} {h_post : GroundHeap}
    (hfr : R.holds h_fr) (hrun : sf.status = .Running)
    (hpc : sf.pc = (MachineRegs.ofState s0).x30)
    (hcs : CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) (MachineRegs.ofState sf))
    (hret : RetRegs xs (MachineRegs.ofState s0) (MachineRegs.ofState sf))
    (hd : h_post.Disjoint (toGroundHeap h_fr))
    (hm : (h_post.union (toGroundHeap h_fr)).Matches sf.mem)
    (hg : GroundHoldsAt sf h_post (segRes (plAt entry) xs x .full)) :
    Specs.Dsl.SubroutineOutcome (vsumDslSpec xs) x R s0 sf := by
  have hg' : GroundHoldsAt sf h_post (ptsTo x .full (floatBytes xs) ∗ emp) :=
    hg.entails (by rw [sepConj_emp]; exact sepConj_elim_right _ _)
  obtain ⟨g1, g2, _, hsub, hpts', _⟩ := peel_ptsTo_full_to_pointsToBytes hg'
  have hsub1 : (toGroundHeap g1).Sub h_post := GroundHeap.sub_trans (gh_sub_union_left _ _) hsub
  have hd1 : (toGroundHeap g1).Disjoint (toGroundHeap h_fr) := GroundHeap.sub_disjoint_left hsub1 hd
  have hm1 : ((toGroundHeap g1).union (toGroundHeap h_fr)).Matches sf.mem :=
    GroundHeap.sub_union_matches_left hsub1 hd hm
  refine Or.inl ⟨⟨hpc, hcs.sp_eq, hrun⟩, ⟨calleeSaved_to_dsl hcs, trivial, trivial⟩, ?_⟩
  refine ⟨Specs.Dsl.Heap.empty.union g1 |>.union h_fr,
    ⟨Specs.Dsl.Heap.empty.union g1, h_fr, ?_, rfl,
      ⟨Specs.Dsl.Heap.empty, g1, dsl_disjoint_empty_left g1, rfl, ⟨rfl, hret.1, hret.2⟩, hpts'⟩, hfr⟩, ?_⟩
  · rw [dsl_union_empty_left]; exact (toGroundHeap_disjoint_iff _ _).mp hd1
  · rw [dsl_union_empty_left]
    exact (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm1)

/-! ## One loop iteration: trusted vector `FADD`, then segment B -/

theorem loop_regs (xs : List (BitVec 32)) (rb0 : MachineRegs) (j : Nat) (sf : State)
    (h : LoopAt xs rb0 j (MachineRegs.ofState sf)) :
    ∃ a8 a9 a10 a11 t, LoopVars xs rb0 j a8 a9 a10 a11 t ∧
      MachineRegs.ofState (execFaddV4S 1#5 0#5 0#5 sf) =
        loopR rb0 a8 a9 a10 a11 (rb0.fpsr ||| (laneAcc xs (j + 1)).flags) (laneAcc xs (j + 1)).toV t := by
  obtain ⟨a8, a9, a10, a11, f, acc, t, heq, hf, hacc, hv⟩ := h
  refine ⟨a8, a9, a10, a11, t, hv, ?_⟩
  obtain ⟨hr, hfl⟩ := faddV4S_chunk xs (laneAcc xs j) j hv.1
  rw [ofState_execFaddV4S_100, heq, laneAcc_succ, ← hr, ← hfl, ← hf, ← hacc, hv.2.2.2.2.2]
  rfl

theorem loop_step {entry : BitVec 64} (hE : EntryOk entry) {xs : List (BitVec 32)} {x : BitVec 64}
    {s0 : State} (hx0 : (MachineRegs.ofState s0).x0 = x)
    (hx1 : (MachineRegs.ofState s0).x1 = BitVec.ofNat 64 xs.length)
    (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) {hF : GroundHeap} {j : Nat} {sf : State}
    {h_post : GroundHeap} (hrun : sf.status = .Running) (hpc : sf.pc = entry + 0x30#64)
    (hloop : LoopAt xs (MachineRegs.ofState s0) j (MachineRegs.ofState sf))
    (hd : h_post.Disjoint hF) (hm : (h_post.union hF).Matches sf.mem)
    (hg : GroundHoldsAt sf h_post (segRes (plAt entry) xs x .full)) :
    StepReachesExt Program.pureMem (Done entry xs x (MachineRegs.ofState s0) hF (j + 1)) sf := by
  have hfetch : fetchWord sf.mem sf.pc = some 0x4e21d400#32 := by
    rw [hpc]; exact fetch_fadd_of_holds hE hg
  refine StepReachesExt.ext_step hrun hfetch decodeExt_fadd ?_
  show StepReachesExt _ _ (execFaddV4S 1#5 0#5 0#5 sf)
  obtain ⟨hmem, hos, htp, hex, hst, hpc'⟩ := execFaddV4S_frame 1#5 0#5 0#5 sf
  obtain ⟨a8, a9, a10, a11, t, hv, hregs⟩ := loop_regs xs _ j sf hloop
  have hg1 := groundHoldsAt_congr hmem hos htp hex hg
  obtain ⟨hva, hsig⟩ := groundHoldsAt_wf hg1
  refine seg_ext (frozenDom := fun _ => false) (ctx := emp) (rb0 := MachineRegs.ofState s0)
    (pc := entry + 0x34#64)
    (by rw [hst]; exact hrun) (by rw [hpc', hpc]; bv_omega) hva hsig hd (by rw [hmem]; exact hm)
    (fun _ h => by cases h) (Entails.trans (affine_elim _) (bupd_intro _)) hg1 ?_
  rw [hregs, emp_sepConj]
  refine Reaches.mono_pre ?_ (vsum_segB (plAt entry) xs x .full _ hx0 hx1 hbnd j a8 a9 a10 a11 t hv)
  rw [segRes, ← sepConj_assoc, sepConj_comm (regsOwn _), sepConj_assoc]
  exact Entails.rfl

/-! ## All iterations: induction on the number of remaining vector iterations -/

theorem vsum_cont {entry : BitVec 64} (hE : EntryOk entry) {xs : List (BitVec 32)} {x : BitVec 64}
    {R : Specs.Dsl.SepProp} {s0 : State} {h_fr : Specs.Dsl.Heap} (hfr : R.holds h_fr)
    (hx0 : (MachineRegs.ofState s0).x0 = x)
    (hx1 : (MachineRegs.ofState s0).x1 = BitVec.ofNat 64 xs.length)
    (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ∀ (m j : Nat) (sf : State), nk xs - j ≤ m →
      Done entry xs x (MachineRegs.ofState s0) (toGroundHeap h_fr) j sf →
      StepReachesExt Program.pureMem (Specs.Dsl.SubroutineOutcome (vsumDslSpec xs) x R s0) sf := by
  intro m
  induction m with
  | zero =>
    intro j sf hm ⟨h_post, hrun, hv, hd, hmt, hg⟩
    rcases hv with ⟨_, hl⟩ | ⟨hpc, hcs, hret⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩ := hl
      unfold nk at hm; omega
    · exact StepReachesExt.here (ret_outcome hfr hrun hpc hcs hret hd hmt hg)
  | succ m ih =>
    intro j sf hm ⟨h_post, hrun, hv, hd, hmt, hg⟩
    rcases hv with ⟨hpc, hl⟩ | ⟨hpc, hcs, hret⟩
    · exact StepReachesExt.trans (loop_step hE hx0 hx1 hbnd hrun hpc hl hd hmt hg)
        (fun t ht => ih (j + 1) t (by omega) ht)
    · exact StepReachesExt.here (ret_outcome hfr hrun hpc hcs hret hd hmt hg)

/-! ## T1 -/

/-- **T1 for `vsum`, all `n`, over the trusted `StepExt` semantics.** -/
theorem vsum_T1 : VSumT1 := by
  intro xs entry hE x R s0 haapcs hwf _ hcode
    ⟨h_tot, ⟨h_pre, h_fr, hd, h_tot_eq, hpre_dsl, hfr_dsl⟩, htot_match⟩
  subst h_tot_eq
  obtain ⟨h1, h2, _, rfl, ⟨rfl, hx0, hx1, hbnd⟩, hpts⟩ := hpre_dsl
  rw [dsl_union_empty_left] at hd htot_match
  have hd_g : (toGroundHeap h2).Disjoint (toGroundHeap h_fr) :=
    (toGroundHeap_disjoint_iff h2 h_fr).mpr hd
  have hm_tot_g : ((toGroundHeap h2).union (toGroundHeap h_fr)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr htot_match
  have hsig_s0 : SigStateInvState s0 :=
    ⟨hwf.2.1.1, hwf.2.1.2, by
      have hr := hwf.2.2
      cases hrl : s0.os.rlimits with
      | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl⟩
  have hlenb : (floatBytes xs).length ≤ 2 ^ 64 := by rw [floatBytes_length]; omega
  obtain ⟨P', hP', hat⟩ := GroundHoldsExactBupd.to_holdsAt_bupd hwf.1 hsig_s0
    (GroundHeap.matches_union_left hd_g hm_tot_g) (dsl_pointsToBytes_to_exact hlenb hpts)
  have hx0' : (MachineRegs.ofState s0).x0 = x := hx0
  have hx1' : (MachineRegs.ofState s0).x1 = BitVec.ofNat 64 xs.length := hx1
  have hA := seg_ext (entry := entry) (rb0 := MachineRegs.ofState s0) (jn := 0)
    (frozenDom := addrRangeDom entry 224) (ctx := CodeAtomLoaded vsumAtom (plAt entry))
    haapcs.2.1 haapcs.1 hwf.1 hsig_s0 hd_g hm_tot_g (frozen_of_codeAt entry s0.mem hcode)
    (codeAtomLoaded_of_codeAt entry hE s0.mem hcode) hat
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hP'))
        (Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) (bupd_frame_l _ _)))
      (vsum_segA (plAt entry) xs x .full _ hx0' hx1' hbnd))
  exact StepReachesExt.trans hA
    (fun t ht => vsum_cont hE hfr_dsl hx0' hx1' hbnd (nk xs) 0 t (Nat.sub_le _ _) ht)

end FPLean.Spikes.VSum
