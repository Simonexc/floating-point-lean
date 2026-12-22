import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem

/-!
# Phase 2, stream B: `sideSmallN`, `sideNoBlk`, `pro3` (fields of `RegionFactsOpen`)

All three zero the 24 registers `v8 … v31` (levels 1–3) by one `movi` and a run of 23 `mov`s (`zeroRun`).
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-! ## Zeroing runs -/

theorem regsAfter_const (dst : Nat → BitVec 5) (v : BitVec 128) (i : BitVec 5) :
    ∀ (ks : List Nat) (vr : BitVec 5 → BitVec 128), ((∃ k ∈ ks, dst k = i) ∨ vr i = v) →
      regsAfter dst ks (fun _ => v) vr i = v := by
  intro ks
  induction ks with
  | nil => rintro vr (⟨k, hk, _⟩ | h); · cases hk
           exact h
  | cons k0 ks ih =>
    intro vr h
    show regsAfter dst ks (fun _ => v) (upd vr (dst k0) v) i = v
    by_cases e : i = dst k0
    · exact ih _ (.inr (by rw [e, upd_eq]))
    · refine ih _ ?_
      rcases h with ⟨k, hk, hd⟩ | h
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact absurd hd.symm e
        · exact .inl ⟨k, hk, hd⟩
      · exact .inr (by rw [upd_ne _ _ e, h])

/-- `mov ds[0], z; …; mov ds[len-1], z` from word `j`, `z` and `ds` covering `v8 … v31`, `z` zero. -/
theorem zeroRun {s0 t : State} {Q : State → Prop} {base : BitVec 64} {ws : List (BitVec 32)}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (ds : List (BitVec 5)) (z : BitVec 5) (j : Nat)
    (h : Tr s0 t (pcAt base j) gr vr fl ps)
    (hc : ∀ k, k < ws.length → fetchWord s0.mem (pcAt base k) = some (ws.getD k 0#32))
    (hj : j + ds.length ≤ ws.length)
    (hd : ∀ i, i < ds.length → decode (ws.getD (j + i) 0#32) = some (iMovV z (ds.getD i 0#5)) ∧
      decodeExt (ws.getD (j + i) 0#32) = none)
    (hz : ∀ k, k < ds.length → ds.getD k 0#5 ≠ z)
    (hall : ∀ i : BitVec 5, 8 ≤ i.toNat → i = z ∨ ∃ k, k < ds.length ∧ ds.getD k 0#5 = i)
    (hv : vr z = 0#128)
    (k : ∀ t' vr', Tr s0 t' (pcAt base (j + ds.length)) gr vr' fl ps →
      (∀ i : BitVec 5, 8 ≤ i.toNat → vr' i = 0#128) → StepReachesExt Program.pureMem Q t') :
    StepReachesExt Program.pureMem Q t := by
  refine movRun Program.pureMem Q s0 base (fun k => ws.getD k 0#32) gr ps fl z 0#128 (fun k => ds.getD k 0#5)
    (List.range ds.length) j t vr (fun i hi => hc _ ?_) (fun i hi => ?_) (fun k hk => hz k (List.mem_range.1 hk))
    hv h fun t' ht' => k t' _ (by simpa using ht') fun i hi => regsAfter_const _ _ _ _ _ ?_
  · rw [List.length_range] at hi; omega
  · rw [List.length_range] at hi
    have e : (List.range ds.length).getD i 0 = i := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
    rw [e]; exact hd i hi
  · rcases hall i hi with rfl | ⟨k, hk, e⟩
    · exact .inr hv
    · exact .inl ⟨k, List.mem_range.2 hk, e⟩

/-- Zero registers `v8 … v31` hold zero levels, for any placement in `v8 … v31`. -/
theorem vat_zeros {E : Env} {t : State} (hz : ∀ i : BitVec 5, 8 ≤ i.toNat → t.vregs.read i = 0#128)
    (reg : Nat → BitVec 5) (hr : ∀ k, k < 8 → 8 ≤ (reg k).toNat) : VAt E t reg (zeros 32) :=
  fun k hk _ => by rw [hz _ (hr k hk), accV_zeros]

theorem lvOK_zeros : LvOK ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ := by simp [LvOK, zeros]

/-! ## `sideSmallN` (`0x4a8–0x50c`) -/

/-- Destinations of the `mov` run at `0x0f0` and at `0x4b0`. -/
def zdA : List (BitVec 5) := [30#5, 31#5, 9#5, 29#5, 26#5, 28#5, 27#5, 8#5, 22#5, 23#5, 24#5, 11#5, 21#5, 20#5,
  25#5, 12#5, 19#5, 18#5, 17#5, 16#5, 15#5, 14#5, 13#5]
/-- Destinations of the `mov` run at `0x564`. -/
def zdB : List (BitVec 5) := [25#5, 12#5, 28#5, 19#5, 18#5, 17#5, 16#5, 15#5, 14#5, 24#5, 13#5, 27#5, 26#5, 23#5,
  29#5, 22#5, 10#5, 30#5, 31#5, 9#5, 8#5, 21#5, 20#5]

theorem sideSmallN_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x4a8 sideSmallNWords) :
    ∀ E, Region code E false (fun s => s.pc = E.pcOf 0x4a8 ∧ Mid E false 0#32 s ∧ E.n ≤ 95)
      (fun t => CutLeft E 0x2a0 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t ∧
        t.regs.read 0#5 = 0#64) := by
  intro E s _ _ hm hs
  obtain ⟨hpc, hmid, _⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x4a8) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (iMovi0 10#5)
  have h1 := (tr_movi0 h0 10#5).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0)
  have h2 := (tr_movz h1 .W64 0#5 0#16).pc_eq (pcAt_succ _ 1)
  refine zeroRun zdA 10#5 2 h2 hc (by decide) (fun i hi => ?_) (by decide) (by decide) (upd_eq _ _ _)
    fun t3 vr3 h3 hz => ?_
  · have : i < 23 := hi
    interval_cases i <;> exact ⟨rfl, by decide⟩
  have h3 := h3.pc_eq (show pcAt (E.pcOf 0x4a8) (2 + zdA.length) = pcAt (E.pcOf 0x4a8) 25 from rfl)
  bstep h3, hc, 25, (.b 0xfffffffffffffd94#64)
  have h4 := tr_b 0xfffffffffffffd94#64 h3
  have hg : ∀ i : BitVec 5, i ≠ 0#5 → upd s.regs.read 0#5 ((0#16).zeroExtend 64) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  have hz' : ∀ i : BitVec 5, 8 ≤ i.toNat → _ := fun i hi => (h4.vregs i).trans (hz i hi)
  refine StepReachesExt.here ⟨keep_of_eq h4.mem fun i hi => (h4.regs i).trans (hg i hi),
    ⟨?_, ?_, lvOK_zeros, Nat.zero_le _, vat_zeros hz' _ (by decide), vat_zeros hz' _ (by decide),
      vat_zeros hz' _ (by decide)⟩, (h4.regs _).trans (upd_eq _ _ _)⟩
  · rw [h4.pc]; unfold pcAt Env.pcOf; bv_omega
  · simpa using mid_of_tr hmid h4 (fun i hi => hg i (by revert i; decide)) fun _ => hg _ (by decide)

/-! ## `sideNoBlk` (`0x558–0x5c0`) -/

theorem sideNoBlk_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x558 sideNoBlkWords) :
    ∀ E, Region code E false
      (fun s => s.pc = E.pcOf 0x558 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ E.m < E.S)
      (fun t => CutLeft E 0x2a8 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t ∧
        t.regs.read 0#5 = 0#64) := by
  intro E s _ _ hm hs
  obtain ⟨hpc, hmid, _, _⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x558) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (iMovi0 11#5)
  have h1 := (tr_movi0 h0 11#5).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0)
  have h2 := (tr_movz h1 .W64 0#5 0#16).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (.ldr .W64 .X64 false (.gpr 21#5) (.Offset .sp 0x20#64))
  have h3 := (tr_ldrX h2 21#5 0x20#64 (spAligned_of hmid.sp hm.spAl)
    (by rw [hmid.sp]; exact frame_canReadN hm 0x20 8 (by decide))).pc_eq (pcAt_succ _ 2)
  rw [hmid.sp, hmid.slots.g21 rfl] at h3
  refine zeroRun zdB 11#5 3 h3 hc (by decide) (fun i hi => ?_) (by decide) (by decide) (upd_eq _ _ _)
    fun t4 vr4 h4 hz => ?_
  · have : i < 23 := hi
    interval_cases i <;> exact ⟨rfl, by decide⟩
  have h4 := h4.pc_eq (show pcAt (E.pcOf 0x558) (3 + zdB.length) = pcAt (E.pcOf 0x558) 26 from rfl)
  bstep h4, hc, 26, (.b 0xfffffffffffffce8#64)
  have h5 := tr_b 0xfffffffffffffce8#64 h4
  have hg : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 21#5 →
      upd (upd s.regs.read 0#5 ((0#16).zeroExtend 64)) 21#5 E.g21 i = s.regs.read i :=
    fun i h h' => by rw [upd_ne _ _ h', upd_ne _ _ h]
  have hz' : ∀ i : BitVec 5, 8 ≤ i.toNat → _ := fun i hi => (h5.vregs i).trans (hz i hi)
  refine StepReachesExt.here ⟨keep_of_tr h5 fun i h1 _ => hg i (by rintro rfl; exact absurd h1 (by decide))
      (by rintro rfl; exact absurd h1 (by decide)),
    ⟨?_, ⟨h5.run, h5.sp.trans hmid.sp, h5.vl.trans hmid.vl, by rw [h5.fpsr, BitVec.or_zero, hmid.fpsr],
      ctl_congr hmid.ctl fun i hi => (h5.regs i).trans (hg i (by revert i; decide) (by revert i; decide)), ?_,
      fun _ => (h5.regs _).trans (upd_eq _ _ _)⟩,
      lvOK_zeros, Nat.zero_le _, vat_zeros hz' _ (by decide), vat_zeros hz' _ (by decide),
      vat_zeros hz' _ (by decide)⟩, (h5.regs _).trans ?_⟩
  · rw [h5.pc]; unfold pcAt Env.pcOf; bv_omega
  · have hsl := hmid.slots
    rw [h5.mem]
    exact ⟨hsl.fp, hsl.lr, hsl.g19, hsl.g20, fun h => absurd h (by decide), hsl.d⟩
  · rw [upd_ne _ _ (by decide), upd_eq]; rfl

/-! ## `pro3` (`0x0c8–0x14c`) -/

theorem pro3_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x0c8 pro3Words) :
    ∀ E, Region code E false (fun s => CutLp E s ∧ 95 < E.n) fun t =>
      if E.m < E.S then t.pc = E.pcOf 0x558 ∧ Mid E true 0#32 t
      else CutBlk E 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t := by
  intro E s hv _ hm hs
  obtain ⟨⟨hpc, hmid, hx0, hx20, hx10, hx11⟩, _⟩ := hs
  have hm56 := m_lt E hv
  have hlp : E.lp ≤ 14 := levelPower_le hm56
  have hS14 : E.S ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hlp
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0xc8) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 10#5) .LSL 0)
  have h1 := (tr_cmpR' h0 7#5 10#5).pc_eq (pcAt_succ _ 0)
  rw [hmid.ctl.x7, hx10] at h1
  bstep h1, hc, 1, (.bCond .LT 0x48c#64)
  have h2 := tr_bc h1 .LT 0x48c#64
  rw [cond_lt (by omega) (by omega)] at h2
  by_cases hlt : E.m < E.S
  · simp only [hlt, decide_true, ↓reduceIte] at h2 ⊢
    refine StepReachesExt.here ⟨keep_of_tr h2 fun _ _ _ => rfl, ?_, ?_⟩
    · rw [h2.pc]; unfold pcAt Env.pcOf; bv_omega
    · simpa using mid_of_tr hmid h2 (fun _ _ => rfl) fun _ => rfl
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
  have h2 := h2.pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (iMovi0 10#5)
  have h3 := (tr_movi0 h2 10#5).pc_eq (pcAt_succ _ 2)
  bstep h3, hc, 3, (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 63 62)
  have h4 := (tr_bf h3 .UBFM 0#5 0#5 63 62 (v := BitVec.ofNat 64 (2 * E.lp))
    (by rw [show (63 : Nat) = 64 - 1 from rfl, show (62 : Nat) = 63 - 1 from rfl,
      bf_lsl _ _ 1 (by decide) (by decide), hx0, shlN]; congr 1; omega)).pc_eq (pcAt_succ _ 3)
  bstep h4, hc, 4, (.bitfield .W64 .UBFM (.gpr 21#5) (.gpr 10#5) 57 56)
  have h5 := (tr_bf h4 .UBFM 21#5 10#5 57 56 (v := BitVec.ofNat 64 (128 * E.S))
    (by rw [show (57 : Nat) = 64 - 7 from rfl, show (56 : Nat) = 63 - 7 from rfl,
      bf_lsl _ _ 7 (by decide) (by decide), upd_ne _ _ (by decide), hx10, shlN]; congr 1; omega)).pc_eq
    (pcAt_succ _ 4)
  bstep h5, hc, 5, (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 10#5) .LSL 0)
  have h6 := (tr_movR' h5 6#5 10#5).pc_eq (pcAt_succ _ 5)
  rw [upd_ne _ _ (by decide : (10#5 : BitVec 5) ≠ 21#5), upd_ne _ _ (by decide : (10#5 : BitVec 5) ≠ 0#5), hx10] at h6
  bstep h6, hc, 6, (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 21#5) (.gpr 9#5) .LSL 0)
  have h7 := (tr_addR' h6 5#5 21#5 9#5 0).pc_eq (pcAt_succ _ 6)
  bstep h7, hc, 7, (.dataProc2 .W64 .LSLV (.gpr 20#5) (.gpr 11#5) (.gpr 20#5))
  have h8 := (tr_lslv h7 20#5 11#5 20#5).pc_eq (pcAt_succ _ 7)
  bstep h8, hc, 8, (.dataProc2 .W64 .LSLV (.gpr 11#5) (.gpr 11#5) (.gpr 0#5))
  have h9 := (tr_lslv h8 11#5 11#5 0#5).pc_eq (pcAt_succ _ 8)
  bstep h9, hc, 9, (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0)
  have h10 := (tr_movz h9 .W64 0#5 0#16).pc_eq (pcAt_succ _ 9)
  refine zeroRun zdA 10#5 10 h10 hc (by decide) (fun i hi => ?_) (by decide) (by decide) (upd_eq _ _ _)
    fun t11 vr11 h11 hz => ?_
  · have : i < 23 := hi
    interval_cases i <;> exact ⟨rfl, by decide⟩
  have h11 := h11.pc_eq (show pcAt (E.pcOf 0xc8) (10 + zdA.length) = pcAt (E.pcOf 0xc8) 33 from rfl)
  bstep h11, hc, 33, .nop
  have h12 := (FPLean.Spikes.Integration.tr_nop h11).pc_eq (pcAt_succ _ 33)
  -- register values
  have r := h12.regs
  have rk : ∀ i : BitVec 5, i ∉ [0#5, 5#5, 6#5, 11#5, 20#5, 21#5] → _ = s.regs.read i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨a0, a5, a6, a11, a20, a21⟩ := hi
    exact (r i).trans (by rw [upd_ne _ _ a0, upd_ne _ _ a11, upd_ne _ _ a20, upd_ne _ _ a5, upd_ne _ _ a6,
      upd_ne _ _ a21, upd_ne _ _ a0])
  have r0 := r 0#5; have r5 := r 5#5; have r6 := r 6#5
  have r11 := r 11#5; have r20 := r 20#5; have r21 := r 21#5
  simp (config := { decide := true }) only [upd, ↓reduceIte] at r0 r5 r6 r11 r20 r21
  have e1 : (BitVec.ofNat 64 E.lp).toNat % 64 = E.lp := by rw [toNat64 (by omega)]; omega
  have e2 : (BitVec.ofNat 64 (2 * E.lp)).toNat % 64 = 2 * E.lp := by rw [toNat64 (by omega)]; omega
  have hz' : ∀ i : BitVec 5, 8 ≤ i.toNat → _ := fun i hi => (h12.vregs i).trans (hz i hi)
  refine StepReachesExt.here ⟨⟨fun a => by rw [h12.mem], fun a => by rw [h12.mem], fun a => by rw [h12.mem],
      fun a _ _ => by rw [h12.mem], fun i h1 h2 => rk i (by revert i; decide)⟩,
    ?_, ⟨h12.run, h12.sp.trans hmid.sp, h12.vl.trans hmid.vl, by rw [h12.fpsr, BitVec.or_zero, hmid.fpsr],
      ctl_congr hmid.ctl fun i hi => rk i (by revert i; decide), slots_congr h12.mem hmid.slots,
      fun h => absurd h (by decide)⟩,
    ⟨?_, ?_, (rk _ (by decide)).trans hx10, ?_, ?_, r21⟩, ?_, lvOK_zeros, by omega,
    vat_zeros hz' _ (by decide), vat_zeros hz' _ (by decide), vat_zeros hz' _ (by decide)⟩
  · rw [h12.pc]; unfold pcAt Env.pcOf; bv_omega
  · rw [r5, hmid.ctl.x9, BitVec.shiftLeft_zero, BitVec.add_comm, Nat.zero_add, Nat.one_mul]
  · rw [r6, Nat.zero_add, Nat.one_mul]
  · rw [r11, hx11, e2, shlN, Nat.shiftLeft_eq]
  · rw [r20, hx11, hx20, e1, shlN, Nat.shiftLeft_eq]
  · rw [r0, Nat.zero_mul]; rfl

end FPLean.Kernels.SVE128
