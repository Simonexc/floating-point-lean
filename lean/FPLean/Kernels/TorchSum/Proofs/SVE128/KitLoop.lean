import FPLean.Kernels.TorchSum.Proofs.SVE128.Kit

/-!
# Phase 2 kit: the 8-accumulator loop, for any register allocation (untrusted, proved)

`Spikes/Body/Block.lean` and `Loop.lean` with the registers as parameters: `r 0 … r 7` the
accumulators, `r 8 … r 11` the scratch registers, `lim` the end-pointer register, `x0` the pointer.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-- The 17 loop words decode to the loop over the registers `r`, `lim`. -/
structure LoopWords (ws : List (BitVec 32)) (r : Nat → BitVec 5) (lim : BitVec 5) : Prop where
  d0 : decode (ws.getD 0 0#32) = some (iLdp (r 8) (r 9) 0#64)
  x0 : decodeExt (ws.getD 0 0#32) = none
  d1 : decode (ws.getD 1 0#32) = some (iLdp (r 10) (r 11) 0x40#64)
  x1 : decodeExt (ws.getD 1 0#32) = none
  d2 : decode (ws.getD 2 0#32) = some (iAdd80)
  x2 : decodeExt (ws.getD 2 0#32) = none
  f3 : decodeExt (ws.getD 3 0#32) = some (.faddV4S (r 8) (r 0) (r 0))
  d4 : decode (ws.getD 4 0#32) = some (iLdur (r 8) 0xffffffffffffffa0#64)
  x4 : decodeExt (ws.getD 4 0#32) = none
  f5 : decodeExt (ws.getD 5 0#32) = some (.faddV4S (r 9) (r 1) (r 1))
  d6 : decode (ws.getD 6 0#32) = some (iLdur (r 9) 0xffffffffffffffe0#64)
  x6 : decodeExt (ws.getD 6 0#32) = none
  f7 : decodeExt (ws.getD 7 0#32) = some (.faddV4S (r 8) (r 2) (r 2))
  d8 : decode (ws.getD 8 0#32) = some (iLdur (r 8) 0xffffffffffffffb0#64)
  x8 : decodeExt (ws.getD 8 0#32) = none
  f9 : decodeExt (ws.getD 9 0#32) = some (.faddV4S (r 10) (r 4) (r 4))
  f10 : decodeExt (ws.getD 10 0#32) = some (.faddV4S (r 11) (r 5) (r 5))
  f11 : decodeExt (ws.getD 11 0#32) = some (.faddV4S (r 8) (r 3) (r 3))
  d12 : decode (ws.getD 12 0#32) = some (iLdur (r 8) 0xfffffffffffffff0#64)
  x12 : decodeExt (ws.getD 12 0#32) = none
  f13 : decodeExt (ws.getD 13 0#32) = some (.faddV4S (r 9) (r 6) (r 6))
  f14 : decodeExt (ws.getD 14 0#32) = some (.faddV4S (r 8) (r 7) (r 7))
  d15 : decode (ws.getD 15 0#32) = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr lim) .LSL 0)
  x15 : decodeExt (ws.getD 15 0#32) = none
  d16 : decode (ws.getD 16 0#32) = some (.bCond .NE 0xffffffffffffffc0#64)
  x16 : decodeExt (ws.getD 16 0#32) = none

/-- State after `m` rows; `pc` is where the loop leaves (`m` = all) or its head. -/
structure LoopG (s : State) (pc p : BitVec 64) (x : Nat → BitVec 32) (r : Nat → BitVec 5) (lim : BitVec 5)
    (acc : List SumTree) (q m : Nat) (u : State) : Prop where
  run : u.status = .Running
  pc : u.pc = pc
  mem : u.mem = s.mem
  os : u.os = s.os
  tp : u.tpidrEl0 = s.tpidrEl0
  ex : u.exclFails = s.exclFails
  dit : u.dit = s.dit
  sp : u.sp = s.sp
  vl : u.sve.vlLen = s.sve.vlLen
  x0 : u.regs.read 0#5 = p + BitVec.ofNat 64 (128 * m)
  regs : ∀ i, i ≠ 0#5 → u.regs.read i = s.regs.read i
  accs : ∀ k, k < 8 → u.vregs.read (r k) = accV x (addRows 32 acc q m) k
  vregs : ∀ i, (∀ k, k < 12 → i ≠ r k) → u.vregs.read i = s.vregs.read i
  fpsr : u.fpsr = s.fpsr ||| loopFlags x acc q m
  pst : u.pstate = subPState (p + BitVec.ofNat 64 (128 * m)) (s.regs.read lim)

variable {ws : List (BitVec 32)} {r : Nat → BitVec 5} {lim : BitVec 5}

/-- Vector `fadd` with the operand values given. -/
theorem tr_faddV {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
    {fl : BitVec 32} {ps : PState} (h : Tr s0 t pc gr vr fl ps) (rm rn rd : BitVec 5) {a b : BitVec 128}
    (ha : vr rn = a) (hb : vr rm = b) :
    Tr s0 (execExt (.faddV4S rm rn rd) t) (pc + 4#64) gr (upd vr rd (FPLean.Spikes.VSum.faddV4SResult a b))
      (fl ||| FPLean.Spikes.VSum.faddV4SFlags a b) ps := by
  subst ha hb; exact tr_fadd h rm rn rd

/-- One iteration. -/
theorem iterG (hw : LoopWords ws r lim) (hlim : (lim == 31#5) = false) (hl0 : lim ≠ 0#5)
    (hinj : ∀ i j, i < 12 → j < 12 → (r i = r j ↔ i = j)) (s : State) (base p : BitVec 64)
    (x : Nat → BitVec 32) (acc : List SumTree) (q : Nat) (hl : acc.length = 32)
    (hrun : s.status = .Running) (hpc : s.pc = base)
    (hc : ∀ k, k < 17 → fetchWord s.mem (pcAt base k) = some (ws.getD k 0#32))
    (hx0 : s.regs.read 0#5 = p) (hacc : ∀ k, k < 8 → s.vregs.read (r k) = accV x acc k)
    (hdata : ∀ k, k < 8 → s.mem.canRead (p + BitVec.ofNat 64 (16 * k)) 16 = true ∧
      s.mem.read128 (p + BitVec.ofNat 64 (16 * k)) = rowV x q k) :
    StepReachesExt Program.pureMem (LoopG s (if p + 0x80#64 = s.regs.read lim then pcAt base 17 else base)
      p x r lim acc q 1) s := by
  have h0 : Tr s s (pcAt base 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hrun).pc_eq (by rw [hpc]; simp [pcAt])
  have hne : ∀ {i j : Nat} {f : BitVec 5 → BitVec 128} {v : BitVec 128}, i < 12 → j < 12 → j ≠ i →
      upd f (r i) v (r j) = f (r j) := fun hi hj h => upd_ne _ _ fun e => h ((hinj _ _ hj hi).1 e)
  have hg3 : upd s.regs.read 0#5 (s.regs.read 0#5 + 0x80#64) 0#5 = p + 0x80#64 := by rw [upd_eq, hx0]
  have ha0 := hacc 0 (by decide)
  obtain ⟨e0, g0⟩ := fadd_accV x acc q 0 hl (by decide)
  have ha1 := hacc 1 (by decide)
  obtain ⟨e1, g1⟩ := fadd_accV x acc q 1 hl (by decide)
  have ha2 := hacc 2 (by decide)
  obtain ⟨e2, g2⟩ := fadd_accV x acc q 2 hl (by decide)
  have ha3 := hacc 3 (by decide)
  obtain ⟨e3, g3⟩ := fadd_accV x acc q 3 hl (by decide)
  have ha4 := hacc 4 (by decide)
  obtain ⟨e4, g4⟩ := fadd_accV x acc q 4 hl (by decide)
  have ha5 := hacc 5 (by decide)
  obtain ⟨e5, g5⟩ := fadd_accV x acc q 5 hl (by decide)
  have ha6 := hacc 6 (by decide)
  obtain ⟨e6, g6⟩ := fadd_accV x acc q 6 hl (by decide)
  have ha7 := hacc 7 (by decide)
  obtain ⟨e7, g7⟩ := fadd_accV x acc q 7 hl (by decide)
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) hw.d0 hw.x0 (by intro h; cases h) ?_
  have h1 := (tr_ldp h0 (r 8) (r 9) 0#64 (by rw [hx0, ad0]; exact (hdata 0 (by decide)).1)
    (by rw [hx0, ad1]; exact (hdata 1 (by decide)).1)).pc_eq (pcAt_succ base 0)
  rw [hx0, ad1, ad0, (hdata 0 (by decide)).2, (hdata 1 (by decide)).2] at h1
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) hw.d1 hw.x1 (by intro h; cases h) ?_
  have h2 := (tr_ldp h1 (r 10) (r 11) 0x40#64 (by rw [hx0, ad4]; exact (hdata 4 (by decide)).1)
    (by rw [hx0, ad5]; exact (hdata 5 (by decide)).1)).pc_eq (pcAt_succ base 1)
  rw [hx0, ad5, ad4, (hdata 4 (by decide)).2, (hdata 5 (by decide)).2] at h2
  refine reach_base h2.run (fetch_tr h2 (hc 2 (by decide))) hw.d2 hw.x2 (by intro h; cases h) ?_
  have h3 := (tr_add80 h2).pc_eq (pcAt_succ base 2)
  refine StepReachesExt.ext_step h3.run (fetch_tr h3 (hc 3 (by decide))) hw.f3 ?_
  have h4 := (tr_faddV h3 (r 8) (r 0) (r 0) (a := accV x acc 0) (b := rowV x q 0)
    (by simp (disch := decide) only [hne, upd_eq, ha0]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 3)
  rw [e0, g0] at h4
  refine reach_base h4.run (fetch_tr h4 (hc 4 (by decide))) hw.d4 hw.x4 (by intro h; cases h) ?_
  have h5 := (tr_ldur h4 (r 8) 0xffffffffffffffa0#64 (by rw [hg3, ad2]; exact (hdata 2 (by decide)).1)).pc_eq (pcAt_succ base 4)
  rw [hg3, ad2, (hdata 2 (by decide)).2] at h5
  refine StepReachesExt.ext_step h5.run (fetch_tr h5 (hc 5 (by decide))) hw.f5 ?_
  have h6 := (tr_faddV h5 (r 9) (r 1) (r 1) (a := accV x acc 1) (b := rowV x q 1)
    (by simp (disch := decide) only [hne, upd_eq, ha1]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 5)
  rw [e1, g1] at h6
  refine reach_base h6.run (fetch_tr h6 (hc 6 (by decide))) hw.d6 hw.x6 (by intro h; cases h) ?_
  have h7 := (tr_ldur h6 (r 9) 0xffffffffffffffe0#64 (by rw [hg3, ad6]; exact (hdata 6 (by decide)).1)).pc_eq (pcAt_succ base 6)
  rw [hg3, ad6, (hdata 6 (by decide)).2] at h7
  refine StepReachesExt.ext_step h7.run (fetch_tr h7 (hc 7 (by decide))) hw.f7 ?_
  have h8 := (tr_faddV h7 (r 8) (r 2) (r 2) (a := accV x acc 2) (b := rowV x q 2)
    (by simp (disch := decide) only [hne, upd_eq, ha2]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 7)
  rw [e2, g2] at h8
  refine reach_base h8.run (fetch_tr h8 (hc 8 (by decide))) hw.d8 hw.x8 (by intro h; cases h) ?_
  have h9 := (tr_ldur h8 (r 8) 0xffffffffffffffb0#64 (by rw [hg3, ad3]; exact (hdata 3 (by decide)).1)).pc_eq (pcAt_succ base 8)
  rw [hg3, ad3, (hdata 3 (by decide)).2] at h9
  refine StepReachesExt.ext_step h9.run (fetch_tr h9 (hc 9 (by decide))) hw.f9 ?_
  have h10 := (tr_faddV h9 (r 10) (r 4) (r 4) (a := accV x acc 4) (b := rowV x q 4)
    (by simp (disch := decide) only [hne, upd_eq, ha4]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 9)
  rw [e4, g4] at h10
  refine StepReachesExt.ext_step h10.run (fetch_tr h10 (hc 10 (by decide))) hw.f10 ?_
  have h11 := (tr_faddV h10 (r 11) (r 5) (r 5) (a := accV x acc 5) (b := rowV x q 5)
    (by simp (disch := decide) only [hne, upd_eq, ha5]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 10)
  rw [e5, g5] at h11
  refine StepReachesExt.ext_step h11.run (fetch_tr h11 (hc 11 (by decide))) hw.f11 ?_
  have h12 := (tr_faddV h11 (r 8) (r 3) (r 3) (a := accV x acc 3) (b := rowV x q 3)
    (by simp (disch := decide) only [hne, upd_eq, ha3]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 11)
  rw [e3, g3] at h12
  refine reach_base h12.run (fetch_tr h12 (hc 12 (by decide))) hw.d12 hw.x12 (by intro h; cases h) ?_
  have h13 := (tr_ldur h12 (r 8) 0xfffffffffffffff0#64 (by rw [hg3, ad7]; exact (hdata 7 (by decide)).1)).pc_eq (pcAt_succ base 12)
  rw [hg3, ad7, (hdata 7 (by decide)).2] at h13
  refine StepReachesExt.ext_step h13.run (fetch_tr h13 (hc 13 (by decide))) hw.f13 ?_
  have h14 := (tr_faddV h13 (r 9) (r 6) (r 6) (a := accV x acc 6) (b := rowV x q 6)
    (by simp (disch := decide) only [hne, upd_eq, ha6]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 13)
  rw [e6, g6] at h14
  refine StepReachesExt.ext_step h14.run (fetch_tr h14 (hc 14 (by decide))) hw.f14 ?_
  have h15 := (tr_faddV h14 (r 8) (r 7) (r 7) (a := accV x acc 7) (b := rowV x q 7)
    (by simp (disch := decide) only [hne, upd_eq, ha7]) (by simp (disch := decide) only [hne, upd_eq])).pc_eq (pcAt_succ base 14)
  rw [e7, g7] at h15
  refine reach_base h15.run (fetch_tr h15 (hc 15 (by decide))) hw.d15 hw.x15 (by intro h; cases h) ?_
  have h16 := (tr_cmpR' h15 0#5 lim (by decide) hlim).pc_eq (pcAt_succ base 15)
  rw [hg3, upd_ne _ _ hl0] at h16
  refine reach_base h16.run (fetch_tr h16 (hc 16 (by decide))) hw.d16 hw.x16 (by intro h; cases h) ?_
  have h17 := tr_bcond 0xffffffffffffffc0#64 h16
  rw [conditionHolds_NE_subPState] at h17
  refine StepReachesExt.here ⟨h17.run, ?_, h17.mem, h17.os, h17.tp, h17.ex, h17.dit, h17.sp, h17.vl, ?_, ?_, ?_, ?_,
    ?_, h17.pst⟩
  · rw [h17.pc]
    by_cases he : p + 0x80#64 = s.regs.read lim
    · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact pcAt_succ base 16
    · rw [if_pos (by rw [bne_iff_ne]; exact he), if_neg he]
      unfold pcAt; bv_omega
  · rw [h17.regs, hg3]
  · intro i hi; rw [h17.regs, upd_ne _ _ hi]
  · intro k hk; rw [h17.vregs]
    interval_cases k <;> simp (disch := decide) only [hne, upd_eq]
  · intro i hi
    rw [h17.vregs]
    have hn : ∀ {j : Nat} {f : BitVec 5 → BitVec 128} {v : BitVec 128}, j < 12 → upd f (r j) v i = f i :=
      fun hj => upd_ne _ _ (hi _ hj)
    simp (disch := decide) only [hn]
  · rw [h17.fpsr, loopFlags, loopFlags, BitVec.or_zero, ← body_flags]

/-- **The loop**, `m ≥ 1` iterations. -/
theorem loopG (hw : LoopWords ws r lim) (hlim : (lim == 31#5) = false) (hl0 : lim ≠ 0#5)
    (hinj : ∀ i j, i < 12 → j < 12 → (r i = r j ↔ i = j)) (base : BitVec 64) (x : Nat → BitVec 32) :
    ∀ (m : Nat) (s : State) (p : BitVec 64) (acc : List SumTree) (q : Nat),
      0 < m → 128 * m < 2 ^ 64 → acc.length = 32 →
      s.status = .Running → s.pc = base →
      (∀ k, k < 17 → fetchWord s.mem (pcAt base k) = some (ws.getD k 0#32)) → s.regs.read 0#5 = p →
      s.regs.read lim = p + BitVec.ofNat 64 (128 * m) →
      (∀ k, k < 8 → s.vregs.read (r k) = accV x acc k) →
      (∀ j k, j < m → k < 8 →
        s.mem.canRead (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) 16 = true ∧
        s.mem.read128 (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) = rowV x (q + j) k) →
      StepReachesExt Program.pureMem (LoopG s (pcAt base 17) p x r lim acc q m) s := by
  intro m
  induction m with
  | zero => intro _ _ _ _ h; omega
  | succ m ih =>
    intro s p acc q _ hm hl hrun hpc hc hx0 hx5 hacc hdata
    have hpre : ∀ k, k < 8 → s.mem.canRead (p + BitVec.ofNat 64 (16 * k)) 16 = true ∧
        s.mem.read128 (p + BitVec.ofNat 64 (16 * k)) = rowV x q k := fun k hk => by
      have := hdata 0 k (by omega) hk
      simpa using this
    refine StepReachesExt.trans (iterG hw hlim hl0 hinj s base p x acc q hl hrun hpc hc hx0 hacc hpre) fun u hu => ?_
    have hwrap : ∀ j, j ≤ m + 1 → (BitVec.ofNat 64 (128 * j)).toNat = 128 * j := fun j hj => by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hm0 : m = 0
    · -- last iteration: exit
      subst hm0
      have he : p + 0x80#64 = s.regs.read lim := by rw [hx5]
      refine StepReachesExt.here ⟨hu.run, ?_, hu.mem, hu.os, hu.tp, hu.ex, hu.dit, hu.sp, hu.vl,
        hu.x0, hu.regs, hu.accs, hu.vregs, ?_, ?_⟩
      · rw [hu.pc]; simp only [he, ↓reduceIte]
      · rw [hu.fpsr]
      · exact hu.pst
    · -- loop back
      have hne : p + 0x80#64 ≠ s.regs.read lim := by
        rw [hx5]; intro h
        have h1 : (0x80#64 : BitVec 64) = BitVec.ofNat 64 (128 * (m + 1)) := by
          have := congrArg (· - p) h
          simpa using this
        have h' := congrArg BitVec.toNat h1
        rw [hwrap (m + 1) (by omega)] at h'
        simp at h'; omega
      have hk := ih u (p + 0x80#64) (addRows 32 acc q 1) (q + 1) (by omega) (by omega)
        (addRows_length acc q hl) hu.run (by rw [hu.pc]; simp only [hne, ↓reduceIte]) (by rw [hu.mem]; exact hc)
        hu.x0 (by rw [hu.regs lim hl0, hx5, addr_row]) hu.accs (fun j k hj hk => by
          rw [hu.mem, addr_row, show q + 1 + j = q + (j + 1) by omega]
          exact hdata (j + 1) k (by omega) hk)
      refine StepReachesExt.trans hk fun v hv => StepReachesExt.here ?_
      refine ⟨hv.run, hv.pc, hv.mem.trans hu.mem, hv.os.trans hu.os, hv.tp.trans hu.tp,
        hv.ex.trans hu.ex, hv.dit.trans hu.dit, hv.sp.trans hu.sp, hv.vl.trans hu.vl, ?_,
        fun i hi => (hv.regs i hi).trans (hu.regs i hi), hv.accs,
        fun i hi => (hv.vregs i hi).trans (hu.vregs i hi), ?_, ?_⟩
      · rw [hv.x0, addr_row]
      · rw [hv.fpsr, hu.fpsr, loopFlags, loopFlags, loopFlags, BitVec.or_zero, BitVec.or_assoc]
      · rw [hv.pst, hu.regs lim hl0, addr_row]

end FPLean.Kernels.SVE128
