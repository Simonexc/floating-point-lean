import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem

/-!
# Phase 2, stream E: `store` (field of `RegionFactsOpen`)

`0x40c–0x464`: horizontal reduction (eight scalar `fadd`s), `*out ⊕ inner`, `str s0, [x14]`, and the
row loop's exit test (`x16 + 1 = 1 = x4`).
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-! ## Scalar rules with flat operand values -/

section Rules

variable {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
  {fl : BitVec 32} {ps : PState}

theorem tr_faddE (h : Tr s0 t pc gr vr fl ps) (m n d : BitVec 5) {a b : BitVec 32}
    (ha : (vr n).truncate 32 = a) (hb : (vr m).truncate 32 = b) :
    Tr s0 (execInstPure (.fpDataProc2 0#2 m 2#4 n d) t) (pc + 4#64) gr
      (upd vr d ((add32 a b).zeroExtend 128)) (fl ||| (fpAdd fpFormat32 .RNE a b).2) ps := by
  subst ha hb; exact tr_faddS h m n d

theorem tr_dupV (h : Tr s0 t pc gr vr fl ps) (n d : BitVec 5) (i : Nat) (hi : i < 4) {a : BitVec 32}
    (ha : lane32 (vr n) i = a) :
    Tr s0 (execInstPure (.simdDupScalar (BitVec.ofNat 5 (8 * i + 4)) n d) t) (pc + 4#64) gr
      (upd vr d (a.zeroExtend 128)) fl ps := by
  subst ha; exact tr_dupS h n d i hi

end Rules

theorem tz (a : BitVec 32) : (a.zeroExtend 128).truncate 32 = a := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## Model: `hsum` / `hsumFlags` written out in the code's order -/

theorem hsum_explicit (x : Nat → BitVec 32) (ps : List SumTree) (fa : SumTree) (hl : ps.length = 32) :
    let P := fun k => ps.getD k .zero
    let t0 := SumTree.add fa (P 0)
    let t1 := SumTree.add (P 1) t0
    let t2 := SumTree.add (P 2) t1
    let t3 := SumTree.add (P 3) t2
    let t4 := SumTree.add t3 (P 4)
    let t5 := SumTree.add (P 5) t4
    let t6 := SumTree.add (P 6) t5
    let t7 := SumTree.add (P 7) t6
    hsum ps fa = t7 ∧ hsumFlags x ps fa = 0#32 ||| topFlag x t0 ||| topFlag x t1 ||| topFlag x t2 |||
      topFlag x t3 ||| topFlag x t4 ||| topFlag x t5 ||| topFlag x t6 ||| topFlag x t7 := by
  match ps, hl with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: rest, _ => exact ⟨rfl, rfl⟩

/-! ## After the store -/

theorem fetch_after_out {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m)
    (hd : Disj code E) (v : BitVec 32) : V2.VisCodeAt code E.entry (m.write32 E.outP v) := by
  intro i hi
  obtain ⟨p, l, r⟩ := hm.codeAt i hi
  have ho := w32_out (m := m) v (hd.code i hi).2
  exact ⟨(w32_perm _ _ _ _).trans p, by simp only [Mem.isLazyFree, ho]; exact l, (read8_of_cells ho).trans r⟩

theorem read64_after_out {code : List (BitVec 8)} {E : Env} {m : Memory} (hd : Disj code E) (v : BitVec 32)
    (c : Nat) (hc : c + 8 ≤ 176) :
    (m.write32 E.outP v).read64 (E.spF + BitVec.ofNat 64 c) = m.read64 (E.spF + BitVec.ofNat 64 c) :=
  read64_congr fun k hk => read8_of_cells <| w32_out v fun h => by
    refine hd.out _ h ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm E.outP, BitVec.sub_add_cancel, BitVec.add_assoc, ofNat_add]
    exact frame_at E (by omega)

theorem slots_after_out {code : List (BitVec 8)} {E : Env} {b : Bool} {m : Memory} (hd : Disj code E)
    (v : BitVec 32) (h : Slots E b m) : Slots E b (m.write32 E.outP v) := by
  refine ⟨?_, ?_, ?_, ?_, fun hb => ?_, fun k hk => ?_⟩
  · have := read64_after_out (m := m) hd v 0 (by decide)
    simp only [BitVec.add_zero] at this
    exact this.trans h.fp
  · exact (read64_after_out hd v 8 (by decide)).trans h.lr
  · exact (read64_after_out hd v 0x10 (by decide)).trans h.g19
  · exact (read64_after_out hd v 0x18 (by decide)).trans h.g20
  · exact (read64_after_out hd v 0x20 (by decide)).trans (h.g21 hb)
  · exact (read64_after_out hd v _ (by omega)).trans (h.d k hk)

theorem read32_of_bytes {m : Memory} {a : BitVec 64} {v : BitVec 32}
    (h : ∀ k, k < 4 → m.read8 (a + BitVec.ofNat 64 k) = (leBytes32 v).getD k 0#8) : m.read32 a = v := by
  have e : m.read32 a = m.read8 (a + BitVec.ofNat 64 3) ++ m.read8 (a + BitVec.ofNat 64 2) ++
      m.read8 (a + BitVec.ofNat 64 1) ++ m.read8 (a + BitVec.ofNat 64 0) := rfl
  rw [e, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  simp only [leBytes32, List.getD_cons_succ, List.getD_cons_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs
  all_goals simp (disch := omega) only [decide_eq_true, Bool.true_and, Nat.zero_add]
  all_goals (congr 1; omega)

/-! ## The field -/

/-- Looks a register up in a chain of updates. -/
local macro "regs" : tactic => `(tactic| try simp (decide := true) only [upd, ↓reduceIte])

set_option maxHeartbeats 1000000 in
/-- `0x40c–0x464`: horizontal reduce, `*out ⊕ inner`, store. -/
theorem store_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x40c storeWords) :
    ∀ E ps fa f, Region code E true (fun s => CutStore E ps fa f s ∧ OutIs E s.mem E.o)
      (CutEpi E (add32 E.o ((hsum ps fa).eval E.x))
        (f ||| hsumFlags E.x ps fa ||| (fpAdd fpFormat32 .RNE E.o ((hsum ps fa).eval E.x)).2)) := by
  intro E ps fa f s hv hd hm hs
  obtain ⟨⟨hpc, hmid, hlen, hv0, hv1, hv2⟩, hout⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hx14 := hmid.ctl.x14
  have hro : s.mem.read32 E.outP = E.o := read32_of_bytes hout
  obtain ⟨eS, eF⟩ := hsum_explicit E.x ps fa hlen
  let P : Nat → BitVec 32 := fun k => (ps.getD k .zero).eval E.x
  let F := fa.eval E.x
  let T0 := add32 F (P 0)
  let T1 := add32 (P 1) T0
  let T2 := add32 (P 2) T1
  let T3 := add32 (P 3) T2
  let T4 := add32 T3 (P 4)
  let T5 := add32 (P 5) T4
  let T6 := add32 (P 6) T5
  let T7 := add32 (P 7) T6
  have L0 := lane32_lanes4 fun l => (ps.getD (4 * 0 + l) .zero).eval E.x
  have L1 := lane32_lanes4 fun l => (ps.getD (4 * 1 + l) .zero).eval E.x
  have hl1 : lane32 (s.vregs.read 0#5) 1 = P 1 := by rw [hv0]; exact L0.2.1
  have hl2 : lane32 (s.vregs.read 0#5) 2 = P 2 := by rw [hv0]; exact L0.2.2.1
  have hl3 : lane32 (s.vregs.read 0#5) 3 = P 3 := by rw [hv0]; exact L0.2.2.2
  have hl5 : lane32 (s.vregs.read 1#5) 1 = P 5 := by rw [hv1]; exact L1.2.1
  have hl6 : lane32 (s.vregs.read 1#5) 2 = P 6 := by rw [hv1]; exact L1.2.2.1
  have hl7 : lane32 (s.vregs.read 1#5) 3 = P 7 := by rw [hv1]; exact L1.2.2.2
  have t0 : ∀ v : BitVec 128, v.truncate 32 = lane32 v 0 := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lane32, hi]
  have hl0 : (s.vregs.read 0#5).truncate 32 = P 0 := by rw [t0, hv0]; exact L0.1
  have hl4 : (s.vregs.read 1#5).truncate 32 = P 4 := by rw [t0, hv1]; exact L1.1
  have hfa : (s.vregs.read 2#5).truncate 32 = F := hv2
  have h0 : Tr s s (pcAt (E.pcOf 0x40c) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.simdDupScalar (BitVec.ofNat 5 (8 * 1 + 4)) 0#5 8#5)
  have h1 := (tr_dupV h0 0#5 8#5 1 (by decide) (a := P 1) (by regs; exact hl1)).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.ldrSimd .S32 3#5 (.Offset (.gpr 14#5) 0#64))
  have h2 := (tr_ldrS h1 3#5 14#5 (by rw [hx14]; exact out_canRead hm)).pc_eq (pcAt_succ _ 1)
  rw [hx14, hro] at h2
  -- T0
  bstep h2, hc, 2, (.fpDataProc2 0#2 0#5 2#4 2#5 2#5)
  have h3 := (tr_faddE h2 0#5 2#5 2#5 (a := F) (b := P 0) (by regs; exact hfa) (by regs; exact hl0)).pc_eq (pcAt_succ _ 2)
  rw [show add32 (F) (P 0) = T0 from rfl] at h3
  bstep h3, hc, 3, (.addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 1#12 false)
  have h4 := (tr_addI h3 16#5 16#5 1#12).pc_eq (pcAt_succ _ 3)
  bstep h4, hc, 4, (.simdDupScalar (BitVec.ofNat 5 (8 * 2 + 4)) 0#5 7#5)
  have h5 := (tr_dupV h4 0#5 7#5 2 (by decide) (a := P 2) (by regs; exact hl2)).pc_eq (pcAt_succ _ 4)
  bstep h5, hc, 5, (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 1#5) .LSL 0)
  have h6 := (tr_addR' h5 9#5 9#5 1#5 0).pc_eq (pcAt_succ _ 5)
  bstep h6, hc, 6, (.simdDupScalar (BitVec.ofNat 5 (8 * 3 + 4)) 0#5 0#5)
  have h7 := (tr_dupV h6 0#5 0#5 3 (by decide) (a := P 3) (by regs; exact hl3)).pc_eq (pcAt_succ _ 6)
  bstep h7, hc, 7, (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 1#5) .LSL 0)
  have h8 := (tr_addR' h7 8#5 8#5 1#5 0).pc_eq (pcAt_succ _ 7)
  bstep h8, hc, 8, (.simdDupScalar (BitVec.ofNat 5 (8 * 1 + 4)) 1#5 6#5)
  have h9 := (tr_dupV h8 1#5 6#5 1 (by decide) (a := P 5) (by regs; exact hl5)).pc_eq (pcAt_succ _ 8)
  -- T1
  bstep h9, hc, 9, (.fpDataProc2 0#2 2#5 2#4 8#5 2#5)
  have h10 := (tr_faddE h9 2#5 8#5 2#5 (a := (P 1)) (b := T0) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 9)
  rw [show add32 ((P 1)) (T0) = T1 from rfl] at h10
  bstep h10, hc, 10, (.simdDupScalar (BitVec.ofNat 5 (8 * 2 + 4)) 1#5 5#5)
  have h11 := (tr_dupV h10 1#5 5#5 2 (by decide) (a := P 6) (by regs; exact hl6)).pc_eq (pcAt_succ _ 10)
  bstep h11, hc, 11, (.simdDupScalar (BitVec.ofNat 5 (8 * 3 + 4)) 1#5 4#5)
  have h12 := (tr_dupV h11 1#5 4#5 3 (by decide) (a := P 7) (by regs; exact hl7)).pc_eq (pcAt_succ _ 11)
  -- T2
  bstep h12, hc, 12, (.fpDataProc2 0#2 2#5 2#4 7#5 2#5)
  have h13 := (tr_faddE h12 2#5 7#5 2#5 (a := (P 2)) (b := T1) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 12)
  rw [show add32 ((P 2)) (T1) = T2 from rfl] at h13
  -- T3
  bstep h13, hc, 13, (.fpDataProc2 0#2 2#5 2#4 0#5 0#5)
  have h14 := (tr_faddE h13 2#5 0#5 0#5 (a := (P 3)) (b := T2) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 13)
  rw [show add32 ((P 3)) (T2) = T3 from rfl] at h14
  -- T4
  bstep h14, hc, 14, (.fpDataProc2 0#2 1#5 2#4 0#5 0#5)
  have h15 := (tr_faddE h14 1#5 0#5 0#5 (a := T3) (b := P 4) (by regs; exact tz _) (by regs; exact hl4)).pc_eq (pcAt_succ _ 14)
  rw [show add32 (T3) (P 4) = T4 from rfl] at h15
  -- T5
  bstep h15, hc, 15, (.fpDataProc2 0#2 0#5 2#4 6#5 0#5)
  have h16 := (tr_faddE h15 0#5 6#5 0#5 (a := (P 5)) (b := T4) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 15)
  rw [show add32 ((P 5)) (T4) = T5 from rfl] at h16
  -- T6
  bstep h16, hc, 16, (.fpDataProc2 0#2 0#5 2#4 5#5 0#5)
  have h17 := (tr_faddE h16 0#5 5#5 0#5 (a := (P 6)) (b := T5) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 16)
  rw [show add32 ((P 6)) (T5) = T6 from rfl] at h17
  -- T7
  bstep h17, hc, 17, (.fpDataProc2 0#2 0#5 2#4 4#5 0#5)
  have h18 := (tr_faddE h17 0#5 4#5 0#5 (a := (P 7)) (b := T6) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 17)
  rw [show add32 ((P 7)) (T6) = T7 from rfl] at h18
  -- R
  bstep h18, hc, 18, (.fpDataProc2 0#2 0#5 2#4 3#5 0#5)
  have h19 := (tr_faddE h18 0#5 3#5 0#5 (a := E.o) (b := T7) (by regs; exact tz _) (by regs; exact tz _)).pc_eq (pcAt_succ _ 18)
  -- 19: str s0, [x14]
  bstep h19, hc, 19, (.strSimd .S32 0#5 (.Offset (.gpr 14#5) 0#64))
  have h20 := (tr_strS h19 0#5 14#5 (by regs; rw [hx14]; exact out_canWrite hm)).pc_eq (pcAt_succ _ 19)
  have e14 : ∀ a b c, upd (upd (upd s.regs.read 16#5 a) 9#5 b) 8#5 c 14#5 = E.outP := fun a b c => by
    regs; exact hx14
  rw [upd_eq, tz, e14] at h20
  have hc' := fetch_of_codeAt' hm (fetch_after_out hm hd (add32 E.o T7)) hcw (by decide)
  bstep h20, hc', 20, (.addSubShift .W64 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 2#5) .LSL 0)
  have h21 := (tr_addR' h20 14#5 14#5 2#5 0).pc_eq (pcAt_succ _ 20)
  bstep h21, hc', 21, (.addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 4#5) .LSL 0)
  have h22 := (tr_cmpR' h21 16#5 4#5).pc_eq (pcAt_succ _ 21)
  bstep h22, hc', 22, (.bCond .NE 0xfffffffffffffc28#64)
  have h23 := tr_bc h22 .NE 0xfffffffffffffc28#64
  generalize (execInstPure _ _ : State) = u at h23 ⊢
  have hr : ∀ i : BitVec 5, i ≠ 16#5 → i ≠ 9#5 → i ≠ 8#5 → i ≠ 14#5 → u.regs.read i = s.regs.read i := by
    intro i a b c d
    rw [h23.regs]; simp only [upd, a, b, c, d, ↓reduceIte]
  have hmem : u.mem = s.mem.write32 E.outP (add32 E.o T7) := h23.mem
  have eV : (hsum ps fa).eval E.x = T7 := by rw [eS]; rfl
  refine StepReachesExt.here ⟨keep_out hm _ hmem fun i h1 _ => hr i (by rintro rfl; simp at h1)
    (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) (by rintro rfl; simp at h1),
    ⟨?_, h23.run, h23.sp.trans hmid.sp, ?_, by rw [hmem]; exact slots_after_out hd _ hmid.slots,
      (hr _ (by decide) (by decide) (by decide) (by decide)).trans (hmid.x21 rfl), ?_⟩⟩
  · rw [h23.pc, conditionHolds_NE_subPState]
    regs
    rw [hmid.ctl.x16, hmid.ctl.x4, ite_eq_right (by decide)]
    unfold pcAt Env.pcOf; bv_omega
  · rw [h23.fpsr, eF, eV]
    show s.fpsr ||| _ = _
    rw [hmid.fpsr]
    simp only [BitVec.or_assoc, BitVec.zero_or]
    rfl
  · rw [hmem, eV]; exact outIs_w32 _

end FPLean.Kernels.SVE128
