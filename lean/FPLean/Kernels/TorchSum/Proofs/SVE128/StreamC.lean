import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem

/-!
# Phase 2, stream C: `left1`, `left2`, `left3`, `sideNoLeft`, `sideNoVt` (fields of `RegionFactsOpen`)
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-- `0x290–0x29c`: L3 swap (`v10`/`v28`), `x21` reloaded. -/
theorem left1_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x290 left1Words) :
    ∀ E b a f, Region code E false (CutBlkDone E b a f)
      (fun t => CutLeft E 0x2a0 (b * E.S) a f t ∧ t.regs.read 0#5 = BitVec.ofNat 64 (b * E.S)) := by
  intro E b a f s _ _ hm hs
  obtain ⟨hpc, hmid, hx0, hlv, hb, _, hl1, hl2, hl3⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hmid.sp hm.spAl
  have h0 : Tr s s (pcAt (E.pcOf 0x290) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (iMovV 28#5 0#5)
  have h1 := (tr_movV' h0 28#5 0#5 _ rfl).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.ldr .W64 .X64 false (.gpr 21#5) (.Offset .sp 0x20#64))
  have h2 := (tr_ldrX h1 21#5 0x20#64 hal
    (by rw [hmid.sp]; exact frame_canReadN hm 0x20 8 (by decide))).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (iMovV 10#5 28#5)
  have h3 := (tr_movV' h2 10#5 28#5 (s.vregs.read 10#5) (upd_ne _ _ (by decide))).pc_eq (pcAt_succ _ 2)
  bstep h3, hc, 3, (iMovV 0#5 10#5)
  have h4 := (tr_movV' h3 0#5 10#5 (s.vregs.read 28#5) (by
    rw [upd_ne _ _ (by decide), upd_eq])).pc_eq (pcAt_succ _ 3)
  rw [hmid.sp, hmid.slots.g21 rfl] at h4
  have gk : ∀ i : BitVec 5, i ≠ 21#5 → upd s.regs.read 21#5 E.g21 i = s.regs.read i := fun i h => upd_ne _ _ h
  refine StepReachesExt.here ⟨keep_of_tr h4 fun i h1 _ => gk i (by rintro rfl; exact absurd h1 (by decide)),
    ⟨?_, ⟨h4.run, h4.sp.trans hmid.sp, h4.vl.trans hmid.vl, by rw [h4.fpsr, BitVec.or_zero, hmid.fpsr],
      ctl_congr hmid.ctl fun i hi => (h4.regs i).trans (gk i (by revert i; decide)), ?_,
      fun _ => (h4.regs _).trans (upd_eq _ _ _)⟩, hlv, hb, ?_, ?_, ?_⟩,
    (h4.regs _).trans ((gk _ (by decide)).trans hx0)⟩
  · rw [h4.pc]; unfold pcAt Env.pcOf; bv_omega
  · have := slots_congr h4.mem hmid.slots
    exact ⟨this.fp, this.lr, this.g19, this.g20, fun h => absurd h (by decide), this.d⟩
  · intro k hk _
    rw [h4.vregs]
    have hh := hl1 k hk (by simp)
    interval_cases k <;> simpa [upd, l1Reg] using hh
  · intro k hk _
    rw [h4.vregs]
    have hh := hl2 k hk (by simp)
    interval_cases k <;> simpa [upd, l2Reg] using hh
  · intro k hk _
    rw [h4.vregs]
    have hh := hl3 k hk (by simp)
    interval_cases k <;> simpa [upd, l3Reg, l3RegS] using hh

/-- `0x2a0–0x2a4`: leftover rows or not. -/
theorem left2_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x2a0 left2Words) :
    ∀ E r0 a f, Region code E false
      (fun s => CutLeft E 0x2a0 r0 a f s ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0) fun t =>
      if r0 < E.m then CutLeft E 0x2a8 r0 a f t ∧ t.regs.read 0#5 = BitVec.ofNat 64 r0
      else CutLeft E 0x534 r0 a f t := by
  intro E r0 a f s hv _ hm hs
  obtain ⟨⟨hpc, hmid, hlv, hr, hl1, hl2, hl3⟩, hx0⟩ := hs
  have hm56 := m_lt E hv
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x2a0) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 0#5) .LSL 0)
  have h1 := (tr_cmpR' h0 7#5 0#5).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.bCond .LE 0x290#64)
  have h2 := tr_bc h1 .LE 0x290#64
  rw [hx0, hmid.ctl.x7, cond_le (by omega) (by omega)] at h2
  generalize (execInstPure (.bCond .LE 0x290#64) (_ : State) : State) = t2 at h2 ⊢
  have hmid2 : Mid E false f t2 := by
    simpa using mid_of_tr hmid h2 (fun _ _ => rfl) fun _ => rfl
  have v1 : VAt E t2 l1Reg a.l1 := fun k hk h => (h2.vregs _).trans (hl1 k hk h)
  have v2 : VAt E t2 l2Reg a.l2 := fun k hk h => (h2.vregs _).trans (hl2 k hk h)
  have v3 : VAt E t2 l3RegS a.l3 := fun k hk h => (h2.vregs _).trans (hl3 k hk h)
  refine StepReachesExt.here ⟨keep_of_eq h2.mem fun i _ => h2.regs i, ?_⟩
  beta_reduce
  by_cases h : r0 < E.m
  · rw [if_pos h]
    refine ⟨⟨?_, hmid2, hlv, hr, v1, v2, v3⟩, (h2.regs _).trans hx0⟩
    rw [h2.pc, if_neg (by simp only [decide_eq_true_eq]; omega)]; unfold pcAt Env.pcOf; bv_omega
  · rw [if_neg h]
    refine ⟨?_, hmid2, hlv, hr, v1, v2, v3⟩
    rw [h2.pc, if_pos (by simp only [decide_eq_true_eq]; omega)]; unfold pcAt Env.pcOf; bv_omega

/-- `0x52c–0x530`: no vector-tail step, `x0 = x18`. -/
theorem sideNoVt_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x52c sideNoVtWords) :
    ∀ E ps f, Region code E false (fun s => CutPs E 0x52c ps f s ∧ E.nT = 0) (CutFold E ps f) := by
  intro E ps f s _ _ hm hs
  obtain ⟨⟨hpc, hmid, hlen, hv⟩, hn⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x52c) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 18#5) .LSL 0)
  have h1 := (tr_movR' h0 0#5 18#5).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.b 0xfffffffffffffe84#64)
  have h2 := FPLean.Spikes.Integration.tr_b 0xfffffffffffffe84#64 h1
  have hg : ∀ i : BitVec 5, i ≠ 0#5 → upd s.regs.read 0#5 (s.regs.read 18#5) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  refine StepReachesExt.here ⟨keep_of_eq h2.mem fun i hi => (h2.regs i).trans (hg i hi), ⟨?_, ?_, hlen, ?_⟩, ?_⟩
  · rw [h2.pc]; unfold pcAt Env.pcOf; bv_omega
  · simpa using mid_of_tr hmid h2 (fun i hi => hg i (by revert i; decide)) fun _ => hg _ (by decide)
  · intro k hk hn; rw [h2.vregs]; exact hv k hk hn
  · rw [h2.regs, upd_eq, hmid.ctl.x18]; simp [Env.iv, hn]

/-- `0x534–0x554`: no leftover row (L0 zeroed). -/
theorem sideNoLeft_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x534 sideNoLeftWords) :
    ∀ E r0 a f, Region code E false
      (fun s => CutLeft E 0x534 r0 a f s ∧ r0 = E.m) (CutComb2 E (zeros 32) a f) := by
  intro E r0 a f s _ _ hm hs
  obtain ⟨⟨hpc, hmid, hlv, _, hl1, hl2, hl3⟩, _⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x534) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (iMovi0 3#5)
  have h1 := (tr_movi0 h0 3#5).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (iMovV 3#5 7#5)
  have h2 := (tr_movV' h1 3#5 7#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (iMovV 3#5 6#5)
  have h3 := (tr_movV' h2 3#5 6#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 2)
  bstep h3, hc, 3, (iMovV 3#5 5#5)
  have h4 := (tr_movV' h3 3#5 5#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 3)
  bstep h4, hc, 4, (iMovV 3#5 2#5)
  have h5 := (tr_movV' h4 3#5 2#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 4)
  bstep h5, hc, 5, (iMovV 3#5 4#5)
  have h6 := (tr_movV' h5 3#5 4#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 5)
  bstep h6, hc, 6, (iMovV 3#5 1#5)
  have h7 := (tr_movV' h6 3#5 1#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 6)
  bstep h7, hc, 7, (iMovV 3#5 0#5)
  have h8 := (tr_movV' h7 3#5 0#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 7)
  bstep h8, hc, 8, (.b 0xfffffffffffffdd0#64)
  have h9 := FPLean.Spikes.Integration.tr_b 0xfffffffffffffdd0#64 h8
  refine StepReachesExt.here ⟨keep_of_eq h9.mem fun i _ => h9.regs i, ?_, ?_, hlv, by simp [zeros],
    ?_, ?_, ?_, ?_⟩
  · rw [h9.pc]; unfold pcAt Env.pcOf; bv_omega
  · simpa using mid_of_tr hmid h9 (fun _ _ => rfl) fun _ => rfl
  · intro k hk
    rw [h9.vregs, accV_zeros]
    interval_cases k <;> simp [upd, lfReg]
  · intro k hk _
    rw [h9.vregs]
    have hh := hl1 k hk (by simp)
    interval_cases k <;> simpa [upd, l1Reg] using hh
  · intro k hk _
    rw [h9.vregs]
    have hh := hl2 k hk (by simp)
    interval_cases k <;> simpa [upd, l2Reg] using hh
  · intro k hk _
    rw [h9.vregs]
    have hh := hl3 k hk (by simp)
    interval_cases k <;> simpa [upd, l3RegS] using hh

/-- `0x2a8–0x2d4`: leftover-loop setup (spills, L0 zeroed). -/
theorem left3_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x2a8 left3Words) :
    ∀ E r0 a f, Region code E false
      (fun s => CutLeft E 0x2a8 r0 a f s ∧ r0 < E.m ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0)
      (CutLeftLoop E r0 a f) := by
  intro E r0 a f s _ _ hm hs
  obtain ⟨⟨hpc, hmid, hlv, hle, hl1, hl2, hl3⟩, hlt, hx0⟩ := hs
  have hc0 := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hmid.sp hm.spAl
  have h0 : Tr s s (pcAt (E.pcOf 0x2a8) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc0, 0, (iMovi0 3#5)
  have h1 := (tr_movi0 h0 3#5).pc_eq (pcAt_succ _ 0)
  bstep h1, hc0, 1, (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 0#5) .LSL 7)
  have h2 := (tr_addR' h1 0#5 9#5 0#5 7).pc_eq (pcAt_succ _ 1)
  bstep h2, hc0, 2, (.stpSimd .Q128 11#5 22#5 (.Offset .sp 0x70#64))
  have hp0 : ∀ a, E.frame a → s.mem.perm a = some Perm.rw := fun a ha => (hm.frameRW a ha).1
  obtain ⟨s1, h3, fo1, sp1, fp1, vl1, st1, r70, r80, lo1⟩ :=
    tr_stpF (E := E) h2 11#5 22#5 0x70 (by decide) hmid.sp hal hp0
  have h3 := h3.pc_eq (pcAt_succ _ 2)
  have hc3 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo1) hcw (by decide)
  bstep h3, hc3, 3, (.stpSimd .Q128 21#5 28#5 (.Offset .sp 0x90#64))
  obtain ⟨s2, h4, fo2, sp2, fp2, vl2, st2, r90, ra0, lo2⟩ :=
    tr_stpF (E := E) h3 21#5 28#5 0x90 (by decide) (sp1.trans hmid.sp)
      (by unfold CpuState.spAligned at *; rw [sp1]; exact hal)
      (fun a ha => (fo1.perm a).trans (hp0 a ha))
  have h4 := h4.pc_eq (pcAt_succ _ 3)
  have fo := frameOnly_trans fo1 fo2
  have hc := fetch_of_codeAt' hm (codeAt_frameOnly hm fo) hcw (by decide)
  bstep h4, hc, 4, (iMovV 3#5 7#5)
  have h5 := (tr_movV' h4 3#5 7#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 4)
  bstep h5, hc, 5, (iMovV 3#5 6#5)
  have h6 := (tr_movV' h5 3#5 6#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 5)
  bstep h6, hc, 6, (iMovV 3#5 5#5)
  have h7 := (tr_movV' h6 3#5 5#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 6)
  bstep h7, hc, 7, (iMovV 3#5 2#5)
  have h8 := (tr_movV' h7 3#5 2#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 7)
  bstep h8, hc, 8, (iMovV 3#5 4#5)
  have h9 := (tr_movV' h8 3#5 4#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 8)
  bstep h9, hc, 9, (iMovV 3#5 1#5)
  have h10 := (tr_movV' h9 3#5 1#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 9)
  bstep h10, hc, 10, (iMovV 3#5 0#5)
  have h11 := (tr_movV' h10 3#5 0#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 10)
  bstep h11, hc, 11, .nop
  have h12 := (FPLean.Spikes.Integration.tr_nop h11).pc_eq (pcAt_succ _ 11)
  have gk : ∀ i : BitVec 5, i ≠ 0#5 →
      upd s.regs.read 0#5 (s.regs.read 9#5 + s.regs.read 0#5 <<< 7) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  have lo : ∀ a, (a - E.spF).toNat < 0x70 → s2.mem.read8 a = s.mem.read8 a := fun a ha => by
    rw [lo2 a (by omega), lo1 a ha]
  have lo64 : ∀ c, c + 8 ≤ 0x70 →
      s2.mem.read64 (E.spF + BitVec.ofNat 64 c) = s.mem.read64 (E.spF + BitVec.ofNat 64 c) :=
    fun c hc => read64_congr fun k hk => lo _ (by
      rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)
  have hsl := hmid.slots
  simp only [Nat.reduceAdd] at r80 ra0
  refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [h12.mem]; exact fo) fun i h1 _ =>
      (h12.regs i).trans (gk i (by rintro rfl; exact absurd h1 (by decide))), ⟨?_, ⟨h12.run,
      h12.sp.trans (sp2.trans (sp1.trans hmid.sp)), h12.vl.trans (vl2.trans (vl1.trans hmid.vl)),
      by rw [h12.fpsr, BitVec.or_zero, fp2, fp1, hmid.fpsr],
      ctl_congr hmid.ctl fun i hi => (h12.regs i).trans (gk i (by revert i; decide)),
      ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), ?_⟩,
      fun h => (h12.regs _).trans ((gk _ (by decide)).trans (hmid.x21 h))⟩, hlv, hle, ?_, ?_, ?_⟩, hlt,
    by rw [h12.regs, upd_eq, hmid.ctl.x9, hx0, shl7], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h12.pc]; unfold pcAt Env.pcOf; bv_omega
  · rw [h12.mem, ← hsl.fp]
    have := lo64 0 (by decide)
    simpa using this
  · rw [h12.mem, ← hsl.lr]; exact lo64 8 (by decide)
  · rw [h12.mem, ← hsl.g19]; exact lo64 0x10 (by decide)
  · rw [h12.mem, ← hsl.g20]; exact lo64 0x18 (by decide)
  · intro k hk; rw [h12.mem, ← hsl.d k hk]; exact lo64 _ (by omega)
  · intro k hk _
    rw [h12.vregs]
    have hh := hl1 k hk (by simp)
    interval_cases k <;> simpa [upd, l1Reg] using hh
  · intro k hk _
    rw [h12.vregs]
    have hh := hl2 k hk (by simp)
    interval_cases k <;> simpa [upd, l2Reg] using hh
  · intro k hk _
    rw [h12.vregs]
    have hh := hl3 k hk (by simp)
    interval_cases k <;> simpa [upd, l3RegS] using hh
  · rw [h12.mem, read128_congr (m := s1.mem) fun k hk => lo2 _ (by
      rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)]
    rw [r70, upd_ne _ _ (by decide)]
    exact hl2 3 (by decide) (by decide)
  · rw [h12.mem, read128_congr (m := s1.mem) fun k hk => lo2 _ (by
      rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)]
    rw [r80, upd_ne _ _ (by decide)]
    exact hl2 6 (by decide) (by decide)
  · rw [h12.mem, r90, upd_ne _ _ (by decide)]
    exact hl2 2 (by decide) (by decide)
  · rw [h12.mem, ra0, upd_ne _ _ (by decide)]
    exact hl3 1 (by decide) (by decide)
  · intro k hk
    rw [h12.vregs, accV_zeros]
    interval_cases k <;> simp [upd, lfReg]

end FPLean.Kernels.SVE128
