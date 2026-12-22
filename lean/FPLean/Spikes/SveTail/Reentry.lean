-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.SveTail.Block
import FPLean.Spikes.VSum.Glue
import FPLean.Spikes.Sum.Lemmas

/-!
# Composition with ProofLib segments around the full-state SVE block (untrusted, proved)

Goal (c) of the SVE-state spike, and the composition of (a) and (b).

* `segment_then_tail` (**into** the block): any `StepReachesExt` fact from a state with `VL = 128`
  (in particular a ProofLib segment turned into `StepReachesExt` by `seg_ext`-style adequacy,
  `Spikes/VSum/Proof.lean`) can be continued by the SVE block. `VL` is *not* in ProofLib's
  postcondition; it is recovered by `StepReachesExt.with_vlLen` (`VlPreserve.lean`). `P0`/`Z3`
  need not be carried: the block's `whilelo`/`ld1w` re-establish them.
* `ofState_tailPost`: at the block exit, ProofLib's register view `MachineRegs.ofState` is that
  at the entry with `x0`, `NZCV`, `FPSR`, `V2`, `V3` updated (`tailRegs`).
* `tail_then_segment` (**out of** the block, back into ProofLib): from the block's entry state, with
  ProofLib's ground resources (`GroundHoldsAt`, heap match, frozen code, VA/signal invariants)
  holding there, any ProofLib `Reaches` segment starting at the exit `pcAt base 7` from
  `regsOwn (tailRegs …)` composes, via ProofLib's own adequacy theorem
  `Reaches.ground_adequacy_stepReaches`, into one `StepReachesExt` from the block entry. The ground
  resources transfer because the block changes neither memory, OS state, `TPIDR_EL0`, nor the
  exclusive-failure oracle (`groundHoldsAt_congr`).
* `tailPre_of_ground` (the block's precondition in ProofLib's vocabulary): `TailPre` from
  `MachineRegs.ofState` equations, the code bytes (`CodeAt tailBytes`, as ProofLib's `codeAt`
  soundness gives them; `tailCode_of_codeAt`) and a read-only `ptsTo` on the array
  (`tailData_of_ptsTo`), plus `VL = 128` from `StepReachesExt.with_vlLen`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 Arm64.Process AtomSep FPLean.Trusted FPLean.Spikes.VSum

/-! ## Into the block -/

/-- A prefix (for example a ProofLib segment) followed by the SVE block. `VL` comes from the
    prefix's start state, not from the prefix's postcondition. -/
theorem segment_then_tail {OsExt VmExt : Type} [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {D Q : CpuState OsExt VmExt → Prop} {s0 : CpuState OsExt VmExt}
    (hseg : StepReachesExt prog D s0) (hvl : s0.sve.vlLen = 0#4)
    (hD : ∀ t, D t → t.sve.vlLen = 0#4 →
      ∃ base xs acc p, (TailPre t base xs acc p) ∧ ∀ u, TailPost t base xs acc u → StepReachesExt prog Q u) :
    StepReachesExt prog Q s0 := by
  refine StepReachesExt.trans (StepReachesExt.with_vlLen hseg) fun t ⟨hd, hv⟩ => ?_
  obtain ⟨base, xs, acc, p, hpre, hk⟩ := hD t hd (hv.trans hvl)
  exact StepReachesExt.trans (sveTailBlock prog t base xs acc p hpre) hk

/-! ## ProofLib's register view at the exit -/

/-- ProofLib registers after the block: `x0`, `NZCV`, `FPSR`, `V2 = zeroExtend (s2)`, `V3`
    (data-dependent) updated. -/
def tailRegs (rb : MachineRegs) (xs : List (BitVec 32)) (acc : BitVec 32) (v3 : BitVec 128) :
    MachineRegs :=
  { rb with
    x0 := tailX0 xs.length
    pstate := { n := false, z := true, c := true, v := false }
    fpsr := rb.fpsr ||| (tailFold xs acc).2
    simd := { rb.simd with v2 := (tailFold xs acc).1.zeroExtend 128, v3 := v3 } }

set_option maxHeartbeats 1000000 in
theorem ofState_tailPost {s t : State} {base : BitVec 64} {xs : List (BitVec 32)} {acc : BitVec 32}
    (h : TailPost s base xs acc t) :
    MachineRegs.ofState t = tailRegs (MachineRegs.ofState s) xs acc (t.vregs.read 3#5) := by
  obtain ⟨_, _, _, _, _, _, _, _, hsp, hv2, hfpsr, hps, hx0, hregs, hvregs⟩ := h
  have r : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i := hregs
  have v : ∀ i : BitVec 5, i ≠ 2#5 → i ≠ 3#5 → t.vregs.read i = s.vregs.read i := hvregs
  simp only [MachineRegs.ofState, tailRegs, SimdRegs.ofVRegFile, hsp, hv2, hfpsr, hps, hx0,
    r 1#5 (by decide), r 2#5 (by decide), r 3#5 (by decide), r 4#5 (by decide), r 5#5 (by decide),
    r 6#5 (by decide), r 7#5 (by decide), r 8#5 (by decide), r 9#5 (by decide),
    r 10#5 (by decide), r 11#5 (by decide), r 12#5 (by decide), r 13#5 (by decide),
    r 14#5 (by decide), r 15#5 (by decide), r 16#5 (by decide), r 17#5 (by decide),
    r 18#5 (by decide), r 19#5 (by decide), r 20#5 (by decide), r 21#5 (by decide),
    r 22#5 (by decide), r 23#5 (by decide), r 24#5 (by decide), r 25#5 (by decide),
    r 26#5 (by decide), r 27#5 (by decide), r 28#5 (by decide), r 29#5 (by decide),
    r 30#5 (by decide),
    v 0#5 (by decide) (by decide), v 1#5 (by decide) (by decide), v 4#5 (by decide) (by decide),
    v 5#5 (by decide) (by decide), v 6#5 (by decide) (by decide), v 7#5 (by decide) (by decide),
    v 8#5 (by decide) (by decide), v 9#5 (by decide) (by decide), v 10#5 (by decide) (by decide),
    v 11#5 (by decide) (by decide), v 12#5 (by decide) (by decide),
    v 13#5 (by decide) (by decide), v 14#5 (by decide) (by decide),
    v 15#5 (by decide) (by decide), v 16#5 (by decide) (by decide),
    v 17#5 (by decide) (by decide), v 18#5 (by decide) (by decide),
    v 19#5 (by decide) (by decide), v 20#5 (by decide) (by decide),
    v 21#5 (by decide) (by decide), v 22#5 (by decide) (by decide),
    v 23#5 (by decide) (by decide), v 24#5 (by decide) (by decide),
    v 25#5 (by decide) (by decide), v 26#5 (by decide) (by decide),
    v 27#5 (by decide) (by decide), v 28#5 (by decide) (by decide),
    v 29#5 (by decide) (by decide), v 30#5 (by decide) (by decide),
    v 31#5 (by decide) (by decide)]

/-! ## Out of the block, back into ProofLib -/

theorem sigStateInv_congr {s t : State} (hos : t.os = s.os) (h : SigStateInvState s) :
    SigStateInvState t := by
  unfold SigStateInvState at *
  rw [show t.sigPending = s.sigPending from congrArg (·.sigPending) hos,
    show t.sigMask = s.sigMask from congrArg (·.sigMask) hos, hos]
  exact h

/-- **Re-entry.** The full-state SVE block from `s`, then any ProofLib segment from the exit
    `pcAt base 7`, as one `StepReachesExt` from `s`; ProofLib's ground hypotheses are required at
    the block *entry* `s` only. The final states are those of ProofLib's adequacy theorem. -/
theorem tail_then_segment {s : State} {base : BitVec 64} {xs : List (BitVec 32)} {acc : BitVec 32}
    {p : BitVec 64} (hpre : TailPre s base xs acc p)
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool} {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop} {R_post : BitVec 64 → MachineRegs → SepProp}
    [∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false)
    (hctx : memPool s.mem frozenDom ⊢ |==> ctx) (hgh : GroundHoldsAt s h_pre P_pre)
    (hreach : ∀ v3 : BitVec 128, Reaches (fun _ => False) (pcAt base 7)
      (ctx ∗ regsOwn (tailRegs (MachineRegs.ofState s) xs acc v3) ∗ P_pre)
      (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    StepReachesExt Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s := by
  refine StepReachesExt.trans (sveTailBlock Program.pureMem s base xs acc p hpre) fun t ht => ?_
  have hregs := ofState_tailPost ht
  obtain ⟨hrun, hpc, _, hmem, hos, htp, hex, _⟩ := ht
  have hgh' := groundHoldsAt_congr hmem hos htp hex hgh
  have h := Reaches.ground_adequacy_stepReaches (P_reg := P_reg) (R_post := R_post)
    hrun hpc (by rw [hmem]; exact hva) (sigStateInv_congr hos hsig) hd (by rw [hmem]; exact hm)
    (by rw [hmem]; exact hfrozen) (by rw [hmem]; exact hctx) hgh'
    (by rw [hregs]; exact hreach _)
  exact stepReachesExt_of_stepReaches_running h (fun _ ⟨_, hr, _⟩ => hr)


/-! ## The block's data precondition from ProofLib's points-to resource -/

theorem metaReadable_eq (m : Memory) (a : BitVec 64) : m.metaReadable a = !m.isLazyFree a := by
  unfold Mem.metaReadable Mem.isLazyFree
  rcases m.cells a with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl

theorem addr_ofNat_add (x : BitVec 64) (a j : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (a + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `TailPre.data` from a byte-level description of the array (as ProofLib's `ptsTo` soundness
    lemmas give it). -/
theorem tailData_of_bytes {m : Memory} {x : BitVec 64} {xs : List (BitVec 32)}
    (hb : ∀ i (hi : i < (FPLean.Spikes.Sum.floatBytes xs).length),
      (m.perm (x + BitVec.ofNat 64 i)).r = true ∧ m.isLazyFree (x + BitVec.ofNat 64 i) = false ∧
      m.read8 (x + BitVec.ofNat 64 i) = (FPLean.Spikes.Sum.floatBytes xs)[i]) :
    ∀ i (hi : i < xs.length), m.canRead (x + BitVec.ofNat 64 (4 * i)) 4 = true ∧
      m.read32 (x + BitVec.ofNat 64 (4 * i)) = xs[i] := by
  intro i hi
  have hl := FPLean.Spikes.Sum.floatBytes_length xs
  have hb' : ∀ j, j < 4 → (m.perm (x + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) = false ∧
      m.read8 (x + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
        (FPLean.Spikes.Sum.floatBytes xs).getD (4 * i + j) 0#8 := by
    intro j hj
    rw [addr_ofNat_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hb (4 * i + j) (by omega)
  obtain ⟨p0, l0, r0⟩ := hb' 0 (by omega)
  obtain ⟨p1, l1, r1⟩ := hb' 1 (by omega)
  obtain ⟨p2, l2, r2⟩ := hb' 2 (by omega)
  obtain ⟨p3, l3, r3⟩ := hb' 3 (by omega)
  refine ⟨?_, ?_⟩
  · simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, metaReadable_eq, Bool.and_true,
      Bool.and_eq_true, BitVec.add_assoc]
    simp only [BitVec.add_assoc] at p0 l0 p1 l1 p2 l2 p3 l3
    simp_all
  · have hw := FPLean.Spikes.Sum.readSlice_floatBytes xs i hi
    rw [← hw]
    simp only [Mem.read32, word32OfBytesLE, Pure.readSlice, List.getD_eq_getElem?_getD,
      List.getElem?_take, List.getElem?_drop] at r0 r1 r2 r3 ⊢
    simp_all

/-- `TailPre.data` from a read-only points-to resource on the array (the form in which the
    `torch.sum` contract owns its input). -/
theorem tailData_of_ptsTo {s : State} {h : GroundHeap} {x : BitVec 64} {xs : List (BitVec 32)}
    {P : SepProp}
    (hp : GroundHoldsAt s h (ptsTo x .discarded (FPLean.Spikes.Sum.floatBytes xs) ∗ P)) :
    ∀ i (hi : i < xs.length), s.mem.canRead (x + BitVec.ofNat 64 (4 * i)) 4 = true ∧
      s.mem.read32 (x + BitVec.ofNat 64 (4 * i)) = xs[i] :=
  tailData_of_bytes (GroundHoldsAt.ptsTo_discarded_sound (hp.entails (sepConj_elim_left _ _))).2

/-! ## The block's code precondition from the code bytes -/

/-- Little-endian bytes of the block (28 bytes). -/
def tailBytes : List (BitVec 8) := FPLean.Spikes.Sum.floatBytes tailWords

theorem tailBytes_word : ∀ k (hk : k < 7), word32OfBytesLE tailBytes (4 * k) = tailWords[k] := by
  decide

/-- `TailPre.code` from the code bytes being mapped `r-x` at `base` (as ProofLib's `codeAt`
    soundness lemma gives it). -/
theorem tailCode_of_codeAt {m : Memory} {base : BitVec 64} (h4 : base.toNat % 4 = 0)
    (hnw : base.toNat + 28 ≤ 2 ^ 64) (hc : CodeAt tailBytes base m) : TailCode m base := by
  intro k hk
  have hl : tailBytes.length = 28 := rfl
  rw [pcAt, fetchWord_of_codeAt k h4 (by rw [hl]; omega) (by rw [hl]; exact hnw) hc,
    tailBytes_word k hk]
  rfl

/-! ## The whole precondition, in ProofLib's vocabulary -/

/-- `TailPre` from ProofLib's register view, the code bytes and the array resource: the form in
    which a ProofLib segment ending at the block's entry delivers its postcondition (`VL` comes from
    `StepReachesExt.with_vlLen`, not from ProofLib). -/
theorem tailPre_of_ground {s : State} {h : GroundHeap} {P : SepProp} {base x : BitVec 64}
    {xs : List (BitVec 32)} {acc : BitVec 32}
    (hrun : s.status = .Running) (hpc : s.pc = base) (hvl : s.sve.vlLen = 0#4)
    (h4 : base.toNat % 4 = 0) (hnw : base.toNat + 28 ≤ 2 ^ 64) (hc : CodeAt tailBytes base s.mem)
    (hx0 : (MachineRegs.ofState s).x0 = 0#64)
    (hx5 : (MachineRegs.ofState s).x5 = BitVec.ofNat 64 xs.length)
    (hx6 : (MachineRegs.ofState s).x6 = x)
    (hv2 : (MachineRegs.ofState s).simd.v2.truncate 32 = acc) (hlen : xs.length ≤ 8)
    (hp : GroundHoldsAt s h (ptsTo x .discarded (FPLean.Spikes.Sum.floatBytes xs) ∗ P)) :
    TailPre s base xs acc x :=
  ⟨hrun, hpc, hvl, tailCode_of_codeAt h4 hnw hc, hx0, hx5, hx6, hlen, tailData_of_ptsTo hp, hv2⟩

end FPLean.Spikes.SveTail
