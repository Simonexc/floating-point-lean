import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem

/-!
# Phase 2, stream A: `pro1` (field of `RegionFactsOpen`)
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

namespace Pro1

/-- Replace the last written register value by an equal one (keeps register files flat). -/
theorem tr_val {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
    {fl : BitVec 32} {ps : PState} {d : BitVec 5} {v v' : BitVec 64}
    (h : Tr s0 t pc (upd gr d v) vr fl ps) (e : v = v') : Tr s0 t pc (upd gr d v') vr fl ps := e ▸ h

/-- The general registers after `0x088`, flat. -/
abbrev gr1 (E : Env) (s : State) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd s.regs.read 7#5 (BitVec.ofNat 64 (E.n + 31))) 7#5 (BitVec.ofNat 64 (E.n))) 15#5 (BitVec.ofNat 64 (E.n + 3))) 15#5 (BitVec.ofNat 64 (E.n))) 7#5 (BitVec.ofNat 64 (E.m))) 15#5 (BitVec.ofNat 64 (E.q))) 29#5 (E.spF)) 18#5 (BitVec.ofNat 64 (8 * E.m))) 5#5 (BitVec.ofNat 64 (E.q) - 2#64)) 14#5 (E.outP)) 17#5 (E.inP)) 5#5 (E.x5₀)) 8#5 (BitVec.ofNat 64 (128 * E.m))) 6#5 (BitVec.ofNat 64 (8 * E.m + 2))) 13#5 (E.x5₀ >>> 1)) 30#5 (0#64 - BitVec.ofNat 64 (128 * E.m))) 13#5 (E.x5₀ >>> 1 + BitVec.ofNat 64 (4 * E.m))) 5#5 (E.x5₀ &&& ~~~1#64)) 13#5 (E.x5₀ >>> 1 + BitVec.ofNat 64 (4 * E.m) + 1#64)) 12#5 (E.x12v)) 30#5 (E.x30v)) 8#5 (E.inP + BitVec.ofNat 64 (128 * E.m))) 13#5 (E.x13v)) 9#5 (E.inP)) 19#5 (BitVec.ofNat 64 (8 * E.m + 1))) 16#5 (0#64)

/-- Look a literal register up in a chain of `upd`s. -/
macro "lk_pro1" : tactic => `(tactic| simp (config := { decide := true }) only [gr1, upd, ↓reduceIte])

/-- `clz` of a non-zero 64-bit number. -/
theorem clz_loop (x : BitVec 64) (l : Nat) (hl : x.getLsbD l = true) (hh : ∀ j, l < j → x.getLsbD j = false) :
    ∀ k, l < k → k ≤ 64 → countLeadingZeros.loop x k = 63 - l := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h1 h2
    unfold countLeadingZeros.loop
    by_cases e : k = l
    · subst e; rw [if_pos hl]
    · rw [hh k (by omega), if_neg (by decide)]; exact ih (by omega) (by omega)

theorem clz_ofNat {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 64) :
    countLeadingZeros (BitVec.ofNat 64 n) = 63 - Nat.log2 n := by
  have hl : Nat.log2 n < 64 := (Nat.log2_lt h0).2 h
  refine clz_loop _ _ ?_ (fun j hj => ?_) 64 hl (by decide)
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_log2 h0]; simp [hl]
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) hj)), Bool.and_false]

/-- `w0 = 64 - clz`. -/
theorem w0_val {c : Nat} (h : c ≤ 56) :
    ((BitVec.zeroExtend 64 0x40#16).truncate 32 - (BitVec.ofNat 64 (64 - c)).truncate 32 : BitVec 32).zeroExtend 64 =
      BitVec.ofNat 64 c := by
  interval_cases c <;> rfl

/-- `tr_val` for the two loads of `ldp`. -/
theorem tr_val2 {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
    {fl : BitVec 32} {ps : PState} {d e : BitVec 5} {v v' w w' : BitVec 64}
    (h : Tr s0 t pc (upd (upd gr d v) e w) vr fl ps) (hv : v = v') (hw : w = w') :
    Tr s0 t pc (upd (upd gr d v') e w') vr fl ps := by subst hv hw; exact h

end Pro1

open Pro1 in
set_option maxHeartbeats 1000000 in
/-- `0x000–0x0ac`: frame push, saves and constants; three exits. -/
theorem pro1_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x000 pro1Words) :
    ∀ E, Region code E false (CutEntry E) fun t =>
      if E.n ≤ 95 then t.pc = E.pcOf 0x4a8 ∧ Mid E false 0#32 t
      else if ceilLog2 E.m ≤ 19 then t.pc = E.pcOf 0x510 ∧ Mid E true 0#32 t
      else t.pc = E.pcOf 0x0b0 ∧ Mid E true 0#32 t ∧ t.regs.read 0#5 = BitVec.ofNat 64 (ceilLog2 E.m) := by
  intro E s hv hdj hm hs
  have hn61 : E.n < 2 ^ 61 := hv.2.1
  have hm56 := m_lt E hv
  have hq62 : E.q < 2 ^ 61 := by unfold Env.q; omega
  have hp0 : ∀ a, E.frame a → s.mem.perm a = some Perm.rw := fun a ha => (hm.frameRW a ha).1
  have hspF : E.spF &&& 0b1111#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact hm.spAl
  have halF : ∀ m', (withSp (s.setMem m') E.spF).spAligned = true := fun m' => by
    show ((E.spF &&& 0b1111#64) == 0#64) = true
    rw [hspF]; rfl
  have hal0 : s.spAligned = true := by
    show ((s.sp &&& 0b1111#64) == 0#64) = true
    rw [hs.sp, show E.sp0 = E.spF + 176#64 by unfold Env.spF; bv_omega]
    have h := hm.spAl
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_add]
    simp; omega
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x000) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hs.run).pc_eq (by rw [hs.pc]; simp [pcAt, Env.pcOf])
  bstep h0, hc, 0, (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0#12 false)
  have h1 := (tr_cmpI h0 4#5 0#12).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.bCond .GT 8#64)
  have h3 := (tr_bc h1 .GT 8#64).pc_eq (pc' := pcAt (E.pcOf 0x000) 3) (by
    rw [hs.x4, if_pos (by decide)]; unfold pcAt; bv_omega)
  bstep h3, hc, 3, (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0#12 false)
  have h4 := (tr_cmpI h3 3#5 0#12).pc_eq (pcAt_succ _ 3)
  have hlt : ConditionHolds .LT (subPState (s.regs.read 3#5) (BitVec.zeroExtend 64 0#12)) = false := by
    rw [hs.x3]; exact (cond_lt (x := E.n) (y := 0) (by omega) (by decide)).trans (by simp)
  bstep h4, hc, 4, (.addSubImm .W64 .ADD (.gpr 7#5) (.gpr 3#5) 31#12 false)
  have h5 := (tr_val (tr_addI h4 7#5 3#5 31#12) (v' := BitVec.ofNat 64 (E.n + 31)) (by rw [hs.x3]; exact ofNat_add _ 31)).pc_eq (pcAt_succ _ 4)
  bstep h5, hc, 5, (.condSelect .W64 .CSEL (.gpr 7#5) (.gpr 7#5) (.gpr 3#5) .LT)
  have h6 := (tr_val (tr_csel h5 7#5 7#5 3#5 .LT) (v' := BitVec.ofNat 64 (E.n)) (by lk_pro1; rw [hlt, if_neg (by decide)]; exact hs.x3)).pc_eq (pcAt_succ _ 5)
  bstep h6, hc, 6, (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 3#5) 3#12 false)
  have h7 := (tr_val (tr_addI h6 15#5 3#5 3#12) (v' := BitVec.ofNat 64 (E.n + 3)) (by lk_pro1; rw [hs.x3]; exact ofNat_add _ 3)).pc_eq (pcAt_succ _ 6)
  bstep h7, hc, 7, (.condSelect .W64 .CSEL (.gpr 15#5) (.gpr 15#5) (.gpr 3#5) .LT)
  have h8 := (tr_val (tr_csel h7 15#5 15#5 3#5 .LT) (v' := BitVec.ofNat 64 (E.n)) (by lk_pro1; rw [hlt, if_neg (by decide)]; exact hs.x3)).pc_eq (pcAt_succ _ 7)
  bstep h8, hc, 8, (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffff50#64))
  obtain ⟨m1, h9, st1⟩ := tr_push (E := E) h8 29#5 30#5 0xffffffffffffff50#64
    (by rw [hs.sp]; unfold Env.spF; bv_omega) hal0 hp0
  have h9 := h9.pc_eq (pcAt_succ _ 8)
  have hc1 := fetch_of_codeAt' hm (codeAt_frameOnly hm st1.fo) hcw (by decide)
  bstep h9, hc1, 9, (.bitfield .W64 .SBFM (.gpr 7#5) (.gpr 7#5) 5 63)
  have h10 := (tr_val (tr_bf h9 .SBFM 7#5 7#5 5 63 rfl) (v' := BitVec.ofNat 64 (E.m)) (by lk_pro1; rw [bf_asr _ _ 5 (by decide)]; exact sshrN (by omega))).pc_eq (pcAt_succ _ 9)
  bstep h10, hc1, 10, (.bitfield .W64 .SBFM (.gpr 15#5) (.gpr 15#5) 2 63)
  have h11 := (tr_val (tr_bf h10 .SBFM 15#5 15#5 2 63 rfl) (v' := BitVec.ofNat 64 (E.q)) (by lk_pro1; rw [bf_asr _ _ 2 (by decide)]; exact sshrN (by omega))).pc_eq (pcAt_succ _ 10)
  bstep h11, hc1, 11, (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
  have h12 := (tr_val (tr_movSp h11 29#5) (v' := E.spF) rfl).pc_eq (pcAt_succ _ 11)
  bstep h12, hc1, 12, (.bitfield .W64 .UBFM (.gpr 18#5) (.gpr 7#5) 61 60)
  have h13 := (tr_val (tr_bf h12 .UBFM 18#5 7#5 61 60 rfl) (v' := BitVec.ofNat 64 (8 * E.m)) (by lk_pro1; rw [bf_lsl _ _ 3 (by decide) (by decide), shlN]; congr 1; omega)).pc_eq (pcAt_succ _ 12)
  bstep h13, hc1, 13, (.addSubImm .W64 .SUB (.gpr 5#5) (.gpr 15#5) 2#12 false)
  have h14 := (tr_val (tr_subI h13 5#5 15#5 2#12) (v' := BitVec.ofNat 64 (E.q) - 2#64) (by lk_pro1; rfl)).pc_eq (pcAt_succ _ 13)
  bstep h14, hc1, 14, (.ldp .W64 false (.gpr 14#5) (.gpr 17#5) (.Offset (.gpr 0#5) 0#64))
  have hd16 : ∀ k, k < 16 → m1.read8 (E.dataP + BitVec.ofNat 64 k) = s.mem.read8 (E.dataP + BitVec.ofNat 64 k) :=
    fun k hk => read8_of_cells (st1.fo.out _ (hdj.ptr k hk).1)
  have hm1 : MemOK code E m1 := memOK_keep (t := s.setMem m1) hm hdj
    (keep_of_frameOnly hm st1.fo fun _ _ _ => rfl)
  have hx0 : s.regs.read 0#5 + 0#64 = E.dataP := by rw [hs.x0, BitVec.add_zero]
  have h15 := tr_ldpXg h14 14#5 17#5 0#5 0#64
    (by lk_pro1; rw [hx0]; rw [← BitVec.add_zero E.dataP]; exact ptr_canRead hm1 0 (by decide))
    (by lk_pro1; rw [hx0]; exact ptr_canRead hm1 8 (by decide))
  have ev1 : (withSp (s.setMem m1) E.spF).mem.read64 (s.regs.read 0#5 + 0#64) = E.outP := by
    rw [hx0]; exact ptr_out hm1
  have ev2 : (withSp (s.setMem m1) E.spF).mem.read64 (s.regs.read 0#5 + 0#64 + 8#64) = E.inP := by
    rw [hx0]; exact ptr_in hm1
  have h15 := (tr_val2 h15 (v' := E.outP) (w' := E.inP) (by lk_pro1; exact ev1) (by lk_pro1; exact ev2)).pc_eq (pcAt_succ _ 14)
  bstep h15, hc1, 15, (.addSubShift .W64 .SUB (.gpr 5#5) (.gpr 5#5) (.gpr 18#5) .LSL 0)
  have h16 := (tr_val (tr_subR h15 5#5 5#5 18#5) (v' := E.x5₀) (by lk_pro1; rfl)).pc_eq (pcAt_succ _ 15)
  bstep h16, hc1, 16, (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 7#5) 57 56)
  have h17 := (tr_val (tr_bf h16 .UBFM 8#5 7#5 57 56 rfl) (v' := BitVec.ofNat 64 (128 * E.m)) (by lk_pro1; rw [bf_lsl _ _ 7 (by decide) (by decide), shlN]; congr 1; omega)).pc_eq (pcAt_succ _ 16)
  bstep h17, hc1, 17, (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 18#5) 2#12 false)
  have h18 := (tr_val (tr_addI h17 6#5 18#5 2#12) (v' := BitVec.ofNat 64 (8 * E.m + 2)) (by lk_pro1; exact ofNat_add _ 2)).pc_eq (pcAt_succ _ 17)
  bstep h18, hc1, 18, (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 5#5) 1 63)
  have h19 := (tr_val (tr_bf h18 .UBFM 13#5 5#5 1 63 rfl) (v' := E.x5₀ >>> 1) (by lk_pro1; exact bf_lsr _ _ 1 (by decide))).pc_eq (pcAt_succ _ 18)
  bstep h19, hc1, 19, (.addSubShift .W64 .SUB (.gpr 30#5) .xzr (.gpr 8#5) .LSL 0)
  have h20 := (tr_val (tr_negR h19 30#5 8#5) (v' := 0#64 - BitVec.ofNat 64 (128 * E.m)) (by lk_pro1)).pc_eq (pcAt_succ _ 19)
  bstep h20, hc1, 20, (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 7#5) .LSL 2)
  have h21 := (tr_val (tr_addR' h20 13#5 13#5 7#5 2) (v' := E.x5₀ >>> 1 + BitVec.ofNat 64 (4 * E.m)) (by lk_pro1; rw [shlN]; congr 2; omega)).pc_eq (pcAt_succ _ 20)
  bstep h21, hc1, 21, (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0xfffffffffffffffe#64)
  have h22 := (tr_val (tr_andI h21 5#5 5#5 0xfffffffffffffffe#64) (v' := E.x5₀ &&& ~~~1#64) (by lk_pro1; rfl)).pc_eq (pcAt_succ _ 21)
  bstep h22, hc1, 22, (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false)
  have h23 := (tr_val (tr_addI h22 13#5 13#5 1#12) (v' := E.x5₀ >>> 1 + BitVec.ofNat 64 (4 * E.m) + 1#64) (by lk_pro1; rfl)).pc_eq (pcAt_succ _ 22)
  bstep h23, hc1, 23, (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 5#5) (.gpr 6#5) .LSL 0)
  have h24 := (tr_val (tr_addR' h23 12#5 5#5 6#5 0) (v' := E.x12v) (by lk_pro1; rw [BitVec.shiftLeft_zero]; rfl)).pc_eq (pcAt_succ _ 23)
  bstep h24, hc1, 24, (.addSubShift .W64 .SUB (.gpr 30#5) (.gpr 30#5) (.gpr 17#5) .LSL 0)
  have h25 := (tr_val (tr_subR h24 30#5 30#5 17#5) (v' := E.x30v) (by lk_pro1; rfl)).pc_eq (pcAt_succ _ 24)
  bstep h25, hc1, 25, (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 17#5) (.gpr 8#5) .LSL 0)
  have h26 := (tr_val (tr_addR' h25 8#5 17#5 8#5 0) (v' := E.inP + BitVec.ofNat 64 (128 * E.m)) (by lk_pro1; rw [BitVec.shiftLeft_zero])).pc_eq (pcAt_succ _ 25)
  bstep h26, hc1, 26, (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 13#5) 59 58)
  have h27 := (tr_val (tr_bf h26 .UBFM 13#5 13#5 59 58 rfl) (v' := E.x13v) (by lk_pro1; exact bf_lsl _ _ 5 (by decide) (by decide))).pc_eq (pcAt_succ _ 26)
  bstep h27, hc1, 27, (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 17#5) .LSL 0)
  have h28 := (tr_val (tr_movR' h27 9#5 17#5) (v' := E.inP) (by lk_pro1)).pc_eq (pcAt_succ _ 27)
  have fo1 := st1.fo
  bstep h28, hc1, 28, (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64))
  obtain ⟨m2, h29, st2⟩ := tr_stpX (E := E) h28 19#5 20#5 0x10 (by decide) rfl (halF _)
    (fun a ha => (fo1.perm a).trans (hp0 a ha))
  have h29 := h29.pc_eq (pcAt_succ _ 28)
  have fo2 := frameOnly_trans fo1 st2.fo
  have hc2 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo2) hcw (by decide)
  bstep h29, hc2, 29, (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 18#5) 1#12 false)
  have h30 := (tr_val (tr_addI h29 19#5 18#5 1#12) (v' := BitVec.ofNat 64 (8 * E.m + 1)) (by lk_pro1; exact ofNat_add _ 1)).pc_eq (pcAt_succ _ 29)
  bstep h30, hc2, 30, (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0)
  have h31 := (tr_val (tr_movz h30 .W64 16#5 0#16) (v' := 0#64) rfl).pc_eq (pcAt_succ _ 30)
  bstep h31, hc2, 31, (.stpSimd .D64 8#5 9#5 (.Offset .sp 0x30#64))
  obtain ⟨m3, h32, st3⟩ := tr_stpD (E := E) h31 8#5 9#5 0x30 (by decide) rfl (halF _)
    (fun a ha => (fo2.perm a).trans (hp0 a ha))
  have h32 := h32.pc_eq (pcAt_succ _ 31)
  have fo3 := frameOnly_trans fo2 st3.fo
  have hc3 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo3) hcw (by decide)
  bstep h32, hc3, 32, (.stpSimd .D64 10#5 11#5 (.Offset .sp 0x40#64))
  obtain ⟨m4, h33, st4⟩ := tr_stpD (E := E) h32 10#5 11#5 0x40 (by decide) rfl (halF _)
    (fun a ha => (fo3.perm a).trans (hp0 a ha))
  have h33 := h33.pc_eq (pcAt_succ _ 32)
  have fo4 := frameOnly_trans fo3 st4.fo
  have hc4 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo4) hcw (by decide)
  bstep h33, hc4, 33, (.stpSimd .D64 12#5 13#5 (.Offset .sp 0x50#64))
  obtain ⟨m5, h34, st5⟩ := tr_stpD (E := E) h33 12#5 13#5 0x50 (by decide) rfl (halF _)
    (fun a ha => (fo4.perm a).trans (hp0 a ha))
  have h34 := h34.pc_eq (pcAt_succ _ 33)
  have fo5 := frameOnly_trans fo4 st5.fo
  have hc5 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo5) hcw (by decide)
  bstep h34, hc5, 34, (.stpSimd .D64 14#5 15#5 (.Offset .sp 0x60#64))
  obtain ⟨m6, h35, st6⟩ := tr_stpD (E := E) h34 14#5 15#5 0x60 (by decide) rfl (halF _)
    (fun a ha => (fo5.perm a).trans (hp0 a ha))
  have h35 := h35.pc_eq (pcAt_succ _ 34)
  have fo6 := frameOnly_trans fo5 st6.fo
  have hc6 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo6) hcw (by decide)
  bstep h35, hc6, 35, (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0x5f#12 false)
  have h36 := (tr_cmpI h35 3#5 0x5f#12).pc_eq (pcAt_succ _ 35)
  bstep h36, hc6, 36, (.bCond .LE 0x418#64)
  have h36 : Tr _ _ _ ((gr1 E s)) _ _ _ := h36
  have h37 := tr_bc h36 .LE 0x418#64
  -- what the stores left in the frame
  have hslots : Slots E false m6 := by
    have a2 := fun c h1 h2 => st2.same.read64 c h1 h2
    have a3 := fun c h1 h2 => st3.same.read64 c h1 h2
    have a4 := fun c h1 h2 => st4.same.read64 c h1 h2
    have a5 := fun c h1 h2 => st5.same.read64 c h1 h2
    have a6 := fun c h1 h2 => st6.same.read64 c h1 h2
    have u : ∀ c, c + 8 ≤ 0x30 → m6.read64 (E.spF + BitVec.ofNat 64 c) = m2.read64 (E.spF + BitVec.ofNat 64 c) :=
      fun c hc => (a6 c (by omega) (by omega)).trans ((a5 c (by omega) (by omega)).trans
        ((a4 c (by omega) (by omega)).trans (a3 c (by omega) (by omega))))
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), ?_⟩
    · have := (u 0 (by decide)).trans ((a2 0 (by decide) (by decide)).trans st1.r1)
      rw [BitVec.add_zero] at this
      rw [this]; lk_pro1; exact hs.x29
    · refine (u 8 (by decide)).trans ((a2 8 (by decide) (by decide)).trans (st1.r2.trans ?_)); lk_pro1; exact hs.x30
    · refine (u 0x10 (by decide)).trans (st2.r1.trans ?_); lk_pro1; exact hs.x19
    · refine (u 0x18 (by decide)).trans (st2.r2.trans ?_); lk_pro1; exact hs.x20
    · intro k hk
      rw [← hs.d k hk]
      interval_cases k
      · exact (a6 0x30 (by decide) (by decide)).trans ((a5 0x30 (by decide) (by decide)).trans
          ((a4 0x30 (by decide) (by decide)).trans st3.r1))
      · exact (a6 0x38 (by decide) (by decide)).trans ((a5 0x38 (by decide) (by decide)).trans
          ((a4 0x38 (by decide) (by decide)).trans st3.r2))
      · exact (a6 0x40 (by decide) (by decide)).trans ((a5 0x40 (by decide) (by decide)).trans st4.r1)
      · exact (a6 0x48 (by decide) (by decide)).trans ((a5 0x48 (by decide) (by decide)).trans st4.r2)
      · exact (a6 0x50 (by decide) (by decide)).trans st5.r1
      · exact (a6 0x58 (by decide) (by decide)).trans st5.r2
      · exact st6.r1
      · exact st6.r2
  have hctl : ∀ t : State, (∀ i ∈ ctlRegs, t.regs.read i = (gr1 E s) i) → Ctl E t := fun t h => by
    constructor
    case x1 => rw [h _ (by decide)]; lk_pro1; exact hs.x1
    case x2 => rw [h _ (by decide)]; lk_pro1; exact hs.x2
    case x3 => rw [h _ (by decide)]; lk_pro1; exact hs.x3
    case x4 => rw [h _ (by decide)]; lk_pro1; exact hs.x4
    all_goals rw [h _ (by decide)]; lk_pro1
    all_goals rfl
  have hhi : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → (gr1 E s) i = s.regs.read i := by
    intro i h1 h2
    have h : i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 := by
      revert i; decide
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lk_pro1
  have hle : ConditionHolds .LE (subPState ((gr1 E s) 3#5) (BitVec.zeroExtend 64 0x5f#12)) = decide (E.n ≤ 95) := by
    rw [show (gr1 E s) 3#5 = BitVec.ofNat 64 E.n by lk_pro1; exact hs.x3]
    exact cond_le (x := E.n) (y := 95) (by omega) (by decide)
  rw [hle] at h37
  by_cases h95 : E.n ≤ 95
  · refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [h37.mem]; exact fo6) fun i a b =>
      (h37.regs i).trans (hhi i a b), ?_⟩
    simp only [if_pos h95]
    refine ⟨?_, h37.run, h37.sp, h37.vl.trans hs.vl, ?_, hctl _ fun i _ => h37.regs i, ?_, fun _ => ?_⟩
    · rw [h37.pc, if_pos (by simpa using h95)]; unfold pcAt Env.pcOf; bv_omega
    · rw [h37.fpsr]; exact congrArg (· ||| 0#32) hs.fpsr
    · rw [h37.mem]; exact hslots
    · rw [h37.regs]; lk_pro1; exact hs.x21
  have h37 := h37.pc_eq (pc' := pcAt (E.pcOf 0x000) 37) (by
    rw [if_neg (by simpa using h95)]; exact pcAt_succ _ 36)
  have hm3 : 3 ≤ E.m := by unfold Env.m; omega
  bstep h37, hc6, 37, (.addSubImm .W64 .SUB (.gpr 5#5) (.gpr 7#5) 1#12 false)
  have h38 := (tr_val (tr_subI h37 5#5 7#5 1#12) (v' := BitVec.ofNat 64 (E.m - 1)) (by lk_pro1; exact subN (show 1 ≤ E.m by omega))).pc_eq (pcAt_succ _ 37)
  bstep h38, hc6, 38, (.moveWide .W32 .MOVZ (.gpr 0#5) 0x40#16 0)
  have h39 := (tr_movz h38 .W32 0#5 0x40#16).pc_eq (pcAt_succ _ 38)
  have hlog : Nat.log2 (E.m - 1) < 56 := (Nat.log2_lt (by omega)).2 (by omega)
  have hcl : ceilLog2 E.m = Nat.log2 (E.m - 1) + 1 := by unfold ceilLog2; rw [if_neg (by omega)]
  bstep h39, hc6, 39, (.dataProc1 .W64 .CLZ (.gpr 5#5) (.gpr 5#5))
  have h40 := (tr_val (tr_clz h39 5#5 5#5) (v' := BitVec.ofNat 64 (64 - ceilLog2 E.m)) (by lk_pro1; rw [clz_ofNat (by omega) (by omega), hcl]; congr 1; omega)).pc_eq (pcAt_succ _ 39)
  bstep h40, hc6, 40, (.str .X64 (.gpr 21#5) (.Offset .sp 0x20#64))
  obtain ⟨m7, h41, foS, r21, sb7⟩ := tr_strX (E := E) h40 21#5 0x20 (by decide) rfl (halF _)
    (fun a ha => (fo6.perm a).trans (hp0 a ha))
  have h41 := h41.pc_eq (pcAt_succ _ 40)
  have fo7 := frameOnly_trans fo6 foS
  have hc7 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo7) hcw (by decide)
  bstep h41, hc7, 41, (.addSubShift .W32 .SUB (.gpr 0#5) (.gpr 0#5) (.gpr 5#5) .LSL 0)
  have h42 := (tr_val (tr_subRw h41 0#5 0#5 5#5) (v' := BitVec.ofNat 64 (ceilLog2 E.m)) (by lk_pro1; exact w0_val (by omega))).pc_eq (pcAt_succ _ 41)
  bstep h42, hc7, 42, (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x13#12 false)
  have h43 := (tr_cmpIw h42 0#5 0x13#12).pc_eq (pcAt_succ _ 42)
  bstep h43, hc7, 43, (.bCond .LE 0x464#64)
  have h44 := tr_bc h43 .LE 0x464#64
  have hle2 : ConditionHolds .LE (subPState (BitVec.truncate 32 (BitVec.ofNat 64 (ceilLog2 E.m)))
      (BitVec.zeroExtend 32 0x13#12)) = decide (ceilLog2 E.m ≤ 19) := by
    have hc56 : ceilLog2 E.m ≤ 56 := by omega
    generalize ceilLog2 E.m = c at hc56 ⊢
    interval_cases c <;> rfl
  rw [upd_eq, hle2] at h44
  have hslots7 : Slots E true m7 := by
    have a7 := fun c h1 h2 => sb7.read64 c h1 h2
    refine ⟨?_, (a7 8 (by decide) (by decide)).trans hslots.lr, (a7 0x10 (by decide) (by decide)).trans hslots.g19,
      (a7 0x18 (by decide) (by decide)).trans hslots.g20, fun _ => ?_, fun k hk =>
      (a7 _ (by omega) (by omega)).trans (hslots.d k hk)⟩
    · have := a7 0 (by decide) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans hslots.fp
    · refine r21.trans ?_; lk_pro1; exact hs.x21
  have hreg : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 5#5 → _ = (gr1 E s) i := fun i a b =>
    (h44.regs i).trans (by rw [upd_ne _ _ a, upd_ne _ _ b, upd_ne _ _ a, upd_ne _ _ b])
  have hmid : Mid E true 0#32 _ := ⟨h44.run, h44.sp, h44.vl.trans hs.vl,
    by rw [h44.fpsr]; exact congrArg (· ||| 0#32) hs.fpsr,
    hctl _ fun i hi => hreg i (by rintro rfl; revert hi; decide) (by rintro rfl; revert hi; decide),
    by rw [h44.mem]; exact hslots7, fun h => by cases h⟩
  refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [h44.mem]; exact fo7) fun i a b =>
    (hreg i (by rintro rfl; revert a; decide) (by rintro rfl; revert a; decide)).trans (hhi i a b), ?_⟩
  simp only [if_neg h95]
  by_cases h19 : ceilLog2 E.m ≤ 19
  · simp only [if_pos h19]
    refine ⟨?_, hmid⟩
    rw [h44.pc, if_pos (by simpa using h19)]; unfold pcAt Env.pcOf; bv_omega
  · simp only [if_neg h19]
    refine ⟨?_, hmid, ?_⟩
    · rw [h44.pc, if_neg (by simpa using h19)]; unfold pcAt Env.pcOf; bv_omega
    · rw [h44.regs, upd_eq]

end FPLean.Kernels.SVE128
