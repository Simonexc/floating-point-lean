-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Outer
import Mathlib.Tactic.IntervalCases

/-!
# Integration skeleton: non-vacuity spot checks (untrusted, proved)

Three of the open `RegionFacts` fields, proved from the instruction semantics against the restated
interface (`Region` with `Disj`; `CutStore` without `OutIs`), each from its code words:
* `noTail_field`: `0x524–0x528` (`sideNoTail`: `movi v2.2s, #0`, `b 0x40c`);
* `epi_field`: `0x468–0x480` (`epi`: `ldp x19, x20`, four `ldp d`, `ldp x29, x30, [sp], #0xb0`, `ret`);
* `comb1_field`: `0x31c–0x320` (`comb1`: `ldp q` reload of the four spilled registers).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail

def noTailWords : List (BitVec 32) := [0x0f000402#32, 0x17ffffb9#32]

/-- `movi v2.2s, #0`. -/
def iMoviD2 : Instr := .simdImmShift false false 0#4 0#3 0#5 0#5 2#5

theorem dn0 : decode (noTailWords.getD 0 0#32) = some iMoviD2 := rfl
theorem dn1 : decode (noTailWords.getD 1 0#32) = some (.b 0xfffffffffffffee4#64) := rfl
theorem xn0 : decodeExt (noTailWords.getD 0 0#32) = none := by decide
theorem xn1 : decodeExt (noTailWords.getD 1 0#32) = none := by decide

theorem exec_j1 {OsExt VmExt : Type} [VmMeta VmExt] (t : CpuState OsExt VmExt) :
    execInstPure iMoviD2 t = (t.writeVReg128 2#5 0#128).advancePC := by
  simp [iMoviD2, execInstPure]

theorem tr_b {OsExt VmExt : Type} [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (off : BitVec 64) (h : Tr s0 t pc gr vr fl ps) :
    Tr s0 (execInstPure (.b off) t) (pc + off) gr vr fl ps := by
  show Tr s0 (t.setPC (t.pc + off)) _ gr vr fl ps
  refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
  show t.pc + _ = _; rw [h.pc]

theorem noTail_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x524 noTailWords) :
    ∀ E ps f, Region code E false (fun s => CutTail E 0x524 ps f s ∧ E.n ≤ 4 * E.iv)
      (CutStore E ps .zero f) := by
  intro E ps f s _ _ hm hs
  obtain ⟨⟨hpc, hmid, hlen, hv0, hv1, _, _⟩, _⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x524) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) dn0 xn0 (by intro h; cases h) ?_
  rw [exec_j1]
  set t1 := (s.writeVReg128 2#5 0#128).advancePC with ht1
  have h1 : Tr s t1 (pcAt (E.pcOf 0x524) 1) s.regs.read (upd s.vregs.read 2#5 0#128) 0#32 s.pstate :=
    ⟨h0.run, by rw [ht1]; show s.pc + 4#64 = _; rw [hpc]; simp [pcAt, Env.pcOf],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [BitVec.or_zero]; rfl, rfl, fun _ => rfl,
      vregs_write _ _ _ _ (fun _ => rfl)⟩
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) dn1 xn1 (by intro h; cases h) ?_
  have h2 := tr_b 0xfffffffffffffee4#64 h1
  refine StepReachesExt.here ⟨keep_of_eq h2.mem (fun i _ => h2.regs i), ?_, ?_, hlen, ?_, ?_, ?_⟩
  · rw [h2.pc]; simp only [pcAt, Env.pcOf]; bv_omega
  · exact ⟨h2.run, h2.sp.trans hmid.sp, h2.vl.trans hmid.vl, by rw [h2.fpsr, BitVec.or_zero, hmid.fpsr],
      ctl_congr hmid.ctl fun i _ => h2.regs i, slots_congr h2.mem hmid.slots,
      fun h => (h2.regs 21#5).trans (hmid.x21 h)⟩
  · exact (h2.vregs 0#5).trans ((upd_ne _ _ (by decide)).trans hv0)
  · exact (h2.vregs 1#5).trans ((upd_ne _ _ (by decide)).trans hv1)
  · rw [h2.vregs 2#5, upd_eq]; rfl

/-! ## `epi` (`0x468–0x480`) -/

def epiWords : List (BitVec 32) :=
  [0xa94153f3#32, 0x6d4327e8#32, 0x6d442fea#32, 0x6d4537ec#32, 0x6d463fee#32, 0xa8cb7bfd#32,
    0xd65f03c0#32]

def iLdpX (r1 r2 : BitVec 5) (off : BitVec 64) : Instr := .ldp .W64 false (.gpr r1) (.gpr r2) (.Offset .sp off)
def iLdpD (v1 v2 : BitVec 5) (off : BitVec 64) : Instr := .ldpSimd .D64 v1 v2 (.Offset .sp off)
def iLdpPost : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0xb0#64)

theorem dE0 : decode (epiWords.getD 0 0#32) = some (iLdpX 19#5 20#5 0x10#64) := rfl
theorem dE1 : decode (epiWords.getD 1 0#32) = some (iLdpD 8#5 9#5 0x30#64) := rfl
theorem dE2 : decode (epiWords.getD 2 0#32) = some (iLdpD 10#5 11#5 0x40#64) := rfl
theorem dE3 : decode (epiWords.getD 3 0#32) = some (iLdpD 12#5 13#5 0x50#64) := rfl
theorem dE4 : decode (epiWords.getD 4 0#32) = some (iLdpD 14#5 15#5 0x60#64) := rfl
theorem dE5 : decode (epiWords.getD 5 0#32) = some iLdpPost := rfl
theorem dE6 : decode (epiWords.getD 6 0#32) = some (.ret (.gpr 30#5)) := rfl
theorem xe' (k : Nat) (hk : k < 7) : decodeExt (epiWords.getD k 0#32) = none := by
  interval_cases k <;> decide

theorem frame_canReadN {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m)
    (j n : Nat) (hj : j + n ≤ 176) : m.canRead (E.spF + BitVec.ofNat 64 j) n = true := by
  simp only [Mem.canRead, Bool.and_eq_true]
  constructor
  · apply allPerm_of
    intro k hk
    have := (hm.frameRW _ (frame_at E (j := j + k) (by omega))).1
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, this]
    rfl
  · apply allMeta_of
    intro k hk
    have := (hm.frameRW _ (frame_at E (j := j + k) (by omega))).2
    rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

section EpiRules

variable {OsExt VmExt : Type} [VmMeta VmExt]

theorem tr_ldpX {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : s0.spAligned = true)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false)
    (hc1 : s0.mem.canRead (s0.sp + off) 8 = true) (hc2 : s0.mem.canRead (s0.sp + off + 8#64) 8 = true) :
    Tr s0 (execInstPure (iLdpX r1 r2 off) t) (pc + 4#64)
      (upd (upd gr r1 (s0.mem.read64 (s0.sp + off))) r2 (s0.mem.read64 (s0.sp + off + 8#64))) vr fl ps := by
  have hal' : t.spAligned = true := by unfold CpuState.spAligned at *; rw [h.sp]; exact hal
  have e : execInstPure (iLdpX r1 r2 off) t =
      ((t.writeReg64 (.gpr r1) (t.mem.read64 (s0.sp + off))).writeReg64 (.gpr r2)
        (t.mem.read64 (s0.sp + off + 8#64))).advancePC := by
    simp only [iLdpX, execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal',
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [evalAddrMode, CpuState.readReg64, h.sp, h.mem]
    rw [show (MemWidth.X64).bytes = 8 from rfl, hc1, hc2]
    rfl
  rw [e, h.mem]
  have r1' := regs_write t gr r1 h1 (s0.mem.read64 (s0.sp + off)) h.regs
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, regs_write _ _ _ h2 _ r1', h.vregs⟩

theorem tr_ldpD {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (v1 v2 : BitVec 5) (off : BitVec 64) (hal : s0.spAligned = true)
    (hc1 : s0.mem.canRead (s0.sp + off) 8 = true) (hc2 : s0.mem.canRead (s0.sp + off + 8#64) 8 = true) :
    Tr s0 (execInstPure (iLdpD v1 v2 off) t) (pc + 4#64) gr
      (upd (upd vr v1 ((s0.mem.read64 (s0.sp + off)).zeroExtend 128)) v2
        ((s0.mem.read64 (s0.sp + off + 8#64)).zeroExtend 128)) fl ps := by
  have hal' : t.spAligned = true := by unfold CpuState.spAligned at *; rw [h.sp]; exact hal
  have e : execInstPure (iLdpD v1 v2 off) t =
      ((t.writeVReg128 v1 ((t.mem.read64 (s0.sp + off)).zeroExtend 128)).writeVReg128 v2
        ((t.mem.read64 (s0.sp + off + 8#64)).zeroExtend 128)).advancePC := by
    show (if !checkAddrSPAligned t _ then _ else _) = _
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal', Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [evalAddrMode, CpuState.readReg64, h.sp, h.mem]
    rw [show (SimdMemSize.D64).bytes = 8 from rfl, hc1, hc2]
    rfl
  rw [e, h.mem]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, h.regs, vregs_write _ _ _ _ (vregs_write _ _ _ _ h.vregs)⟩

end EpiRules

theorem exec_ldpPost (t : State) (hal : t.spAligned = true) (hc1 : t.mem.canRead t.sp 8 = true)
    (hc2 : t.mem.canRead (t.sp + 8#64) 8 = true) :
    execInstPure iLdpPost t =
      (((t.writeReg64 .sp (t.sp + 0xb0#64)).writeReg64 (.gpr 29#5) (t.mem.read64 t.sp)).writeReg64
        (.gpr 30#5) (t.mem.read64 (t.sp + 8#64))).advancePC := by
  simp only [iLdpPost, execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [evalAddrMode, CpuState.readReg64, show (MemWidth.X64).bytes = 8 from rfl, hc1, hc2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem addN (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem epi_last {code : List (BitVec 8)} (hcw : CodeHasWords code 0x468 epiWords) {E : Env} {f : BitVec 32}
    {s t5 : State} (hm : MemOK code E s.mem) (hsp : s.sp = E.spF)
    (hsl : Slots E false s.mem) (hfp : s.fpsr = E.fpsr0 ||| f)
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {ps : PState}
    (h5 : Tr s t5 (pcAt (E.pcOf 0x468) 5) gr vr 0#32 ps)
    (g19 : gr 19#5 = E.g19) (g20 : gr 20#5 = E.g20) (g21 : gr 21#5 = E.g21)
    (ghi : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → gr i = s.regs.read i)
    (vd : ∀ k, k < 8 → (vr (BitVec.ofNat 5 (8 + k))).truncate 64 = E.d k) :
    StepReachesExt Program.pureMem (fun t => Keep E false s t ∧ CutRet E f t) (execInstPure iLdpPost t5) := by
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hsp hm.spAl
  have hal5 : t5.spAligned = true := by unfold CpuState.spAligned at *; rw [h5.sp]; exact hal
  have c5a : t5.mem.canRead t5.sp 8 = true := by
    rw [h5.mem, h5.sp, hsp]; have := frame_canReadN hm 0 8 (by decide); simpa using this
  have c5b : t5.mem.canRead (t5.sp + 8#64) 8 = true := by
    rw [h5.mem, h5.sp, hsp]; exact frame_canReadN hm 8 8 (by decide)
  rw [exec_ldpPost t5 hal5 c5a c5b]
  set T := (((t5.writeReg64 .sp (t5.sp + 0xb0#64)).writeReg64 (.gpr 29#5) (t5.mem.read64 t5.sp)).writeReg64
        (.gpr 30#5) (t5.mem.read64 (t5.sp + 8#64))).advancePC with hT
  have hTr : ∀ i, T.regs.read i = upd (upd gr 29#5 (t5.mem.read64 t5.sp)) 30#5
      (t5.mem.read64 (t5.sp + 8#64)) i :=
    regs_write _ (upd gr 29#5 (t5.mem.read64 t5.sp)) 30#5 (by decide) (t5.mem.read64 (t5.sp + 8#64))
      (regs_write (t5.writeReg64 .sp (t5.sp + 0xb0#64)) gr 29#5 (by decide) (t5.mem.read64 t5.sp)
        (fun i => h5.regs i))
  have hTpc : T.pc = pcAt (E.pcOf 0x468) 6 := by
    show t5.pc + 4#64 = _; rw [h5.pc, pcAt_succ]
  have hTm : T.mem = s.mem := h5.mem
  refine reach_base (by rw [hT]; exact h5.run) (by rw [hTpc, hTm]; exact hc 6 (by decide)) dE6
    (xe' 6 (by decide)) (by intro h; cases h) ?_
  have sp5 : t5.sp = E.spF := h5.sp.trans hsp
  rw [h5.mem, sp5] at hTr
  refine StepReachesExt.here ⟨⟨fun a => by rw [← hTm]; rfl, fun a => by rw [← hTm]; rfl,
    fun a => by rw [← hTm]; rfl, fun a _ _ => by rw [← hTm]; rfl, fun i hi1 hi2 => ?_⟩, ?_⟩
  · show T.regs.read i = _
    rw [hTr, upd_ne _ _ (by intro h; subst h; simp at hi2), upd_ne _ _ (by intro h; subst h; simp at hi2)]
    exact ghi i hi1 hi2
  refine ⟨?_, h5.run, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show T.readReg64 (.gpr 30#5) = _
    simp only [CpuState.readReg64, show ((30#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [hTr, upd_eq]; exact hsl.lr
  · show t5.sp + 0xb0#64 = _
    rw [sp5]; unfold Env.spF; bv_omega
  · show t5.fpsr = _; rw [h5.fpsr, BitVec.or_zero, hfp]
  · show T.regs.read 19#5 = _
    rw [hTr, upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact g19
  · show T.regs.read 20#5 = _
    rw [hTr, upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact g20
  · show T.regs.read 21#5 = _
    rw [hTr, upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact g21
  · show T.regs.read 29#5 = _
    rw [hTr, upd_ne _ _ (by decide), upd_eq]; exact hsl.fp
  · intro k hk
    show (t5.vregs.read (BitVec.ofNat 5 (8 + k))).truncate 64 = _
    rw [h5.vregs]; exact vd k hk

theorem epi_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x468 epiWords) :
    ∀ E r f, Region code E false (CutEpi E r f) (CutRet E f) := by
  intro E r f s _ _ hm hs
  obtain ⟨hpc, hrun, hsp, hfp, hsl, hx21, _⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hsp hm.spAl
  have cr : ∀ j, j + 8 ≤ 176 → s.mem.canRead (s.sp + BitVec.ofNat 64 j) 8 = true := fun j hj => by
    rw [hsp]; exact frame_canReadN hm j 8 hj
  have cr' : ∀ j, j + 16 ≤ 176 → s.mem.canRead (s.sp + BitVec.ofNat 64 j + 8#64) 8 = true := fun j hj => by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addN]; exact cr (j + 8) (by omega)
  have h0 : Tr s s (pcAt (E.pcOf 0x468) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hrun).pc_eq (by rw [hpc]; simp [pcAt])
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) dE0 (xe' 0 (by decide)) (by intro h; cases h) ?_
  have h1 := (tr_ldpX h0 19#5 20#5 (BitVec.ofNat 64 0x10) hal (by decide) (by decide) (cr 0x10 (by decide))
    (cr' 0x10 (by decide))).pc_eq (pcAt_succ _ 0)
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) dE1 (xe' 1 (by decide)) (by intro h; cases h) ?_
  have h2 := (tr_ldpD h1 8#5 9#5 (BitVec.ofNat 64 0x30) hal (cr 0x30 (by decide))
    (cr' 0x30 (by decide))).pc_eq (pcAt_succ _ 1)
  refine reach_base h2.run (fetch_tr h2 (hc 2 (by decide))) dE2 (xe' 2 (by decide)) (by intro h; cases h) ?_
  have h3 := (tr_ldpD h2 10#5 11#5 (BitVec.ofNat 64 0x40) hal (cr 0x40 (by decide))
    (cr' 0x40 (by decide))).pc_eq (pcAt_succ _ 2)
  refine reach_base h3.run (fetch_tr h3 (hc 3 (by decide))) dE3 (xe' 3 (by decide)) (by intro h; cases h) ?_
  have h4 := (tr_ldpD h3 12#5 13#5 (BitVec.ofNat 64 0x50) hal (cr 0x50 (by decide))
    (cr' 0x50 (by decide))).pc_eq (pcAt_succ _ 3)
  refine reach_base h4.run (fetch_tr h4 (hc 4 (by decide))) dE4 (xe' 4 (by decide)) (by intro h; cases h) ?_
  have h5 := (tr_ldpD h4 14#5 15#5 (BitVec.ofNat 64 0x60) hal (cr 0x60 (by decide))
    (cr' 0x60 (by decide))).pc_eq (pcAt_succ _ 4)
  refine reach_base h5.run (fetch_tr h5 (hc 5 (by decide))) dE5 (xe' 5 (by decide)) (by intro h; cases h) ?_
  refine epi_last hcw hm hsp hsl hfp h5 ?_ ?_ ?_ ?_ ?_
  · rw [upd_ne _ _ (by decide), upd_eq, hsp]; exact hsl.g19
  · rw [upd_eq, hsp, addN]; exact hsl.g20
  · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact hx21
  · intro i hi1 _
    rw [upd_ne _ _ (by intro h; subst h; simp at hi1), upd_ne _ _ (by intro h; subst h; simp at hi1)]
  · intro k hk
    have hd := hsl.d k hk
    interval_cases k <;> simp only [upd, hsp, addN] at hd ⊢ <;> simp <;> exact hd

/-! ## `comb1` (`0x31c–0x320`) -/

def comb1Words : List (BitVec 32) := [0xad43dbeb#32, 0xad44f3f5#32]

theorem dC0 : decode (comb1Words.getD 0 0#32) = some (.ldpSimd .Q128 11#5 22#5 (.Offset .sp 0x70#64)) := rfl
theorem dC1 : decode (comb1Words.getD 1 0#32) = some (.ldpSimd .Q128 21#5 28#5 (.Offset .sp 0x90#64)) := rfl
theorem xC0 : decodeExt (comb1Words.getD 0 0#32) = none := by decide
theorem xC1 : decodeExt (comb1Words.getD 1 0#32) = none := by decide

theorem comb1_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x31c comb1Words) :
    ∀ E r0 a f, Region code E false (CutComb1 E r0 a f)
      (CutComb2 E (addRows 32 (zeros 32) r0 (E.m - r0)) a f) := by
  intro E r0 a f s _ _ hm hs
  obtain ⟨hpc, hmid, hlv, _, hsp, hl0, hl1, hl2, hl3⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hmid.sp hm.spAl
  have h0 : Tr s s (pcAt (E.pcOf 0x31c) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) dC0 xC0 (by intro h; cases h) ?_
  have h1 := (tr_ldpSP h0 11#5 22#5 0x70#64 hal
    (by rw [hmid.sp]; exact frame_canRead hm 0x70 (by decide))
    (by rw [hmid.sp, spF_add]; exact frame_canRead hm 0x80 (by decide))).pc_eq (pcAt_succ _ 0)
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) dC1 xC1 (by intro h; cases h) ?_
  have h2 := tr_ldpSP h1 21#5 28#5 0x90#64 hal
    (by rw [hmid.sp]; exact frame_canRead hm 0x90 (by decide))
    (by rw [hmid.sp, spF_add]; exact frame_canRead hm 0xa0 (by decide))
  simp only [hmid.sp, spF_add, BitVec.reduceAdd] at h2
  obtain ⟨sp1, sp2, sp3, sp4⟩ := hsp
  refine StepReachesExt.here ⟨keep_of_eq h2.mem (fun i _ => h2.regs i), ?_,
    ⟨h2.run, h2.sp.trans hmid.sp, h2.vl.trans hmid.vl, by rw [h2.fpsr, BitVec.or_zero, hmid.fpsr],
      ctl_congr hmid.ctl fun i _ => h2.regs i, slots_congr h2.mem hmid.slots,
      fun h => (h2.regs 21#5).trans (hmid.x21 h)⟩, hlv, addRows_len _ _ _ (by simp [zeros]), ?_, ?_, ?_, ?_⟩
  · rw [h2.pc]; unfold pcAt Env.pcOf; bv_omega
  · intro k hk
    rw [h2.vregs, ← hl0 k hk]
    interval_cases k <;> simp [upd, lfReg]
  · intro k hk hs
    rw [h2.vregs, ← hl1 k hk hs]
    interval_cases k <;> simp [upd, l1Reg]
  · intro k hk _
    rw [h2.vregs]
    interval_cases k
    · simpa [upd, l2Reg] using hl2 0 (by decide) (by decide)
    · simpa [upd, l2Reg] using hl2 1 (by decide) (by decide)
    · simpa [upd, l2Reg] using sp3
    · simpa [upd, l2Reg] using sp1
    · simpa [upd, l2Reg] using hl2 4 (by decide) (by decide)
    · simpa [upd, l2Reg] using hl2 5 (by decide) (by decide)
    · simpa [upd, l2Reg] using sp2
    · simpa [upd, l2Reg] using hl2 7 (by decide) (by decide)
  · intro k hk _
    rw [h2.vregs]
    interval_cases k
    · simpa [upd, l3RegS] using hl3 0 (by decide) (by decide)
    · simpa [upd, l3RegS] using sp4
    · simpa [upd, l3RegS] using hl3 2 (by decide) (by decide)
    · simpa [upd, l3RegS] using hl3 3 (by decide) (by decide)
    · simpa [upd, l3RegS] using hl3 4 (by decide) (by decide)
    · simpa [upd, l3RegS] using hl3 5 (by decide) (by decide)
    · simpa [upd, l3RegS] using hl3 6 (by decide) (by decide)
    · simpa [upd, l3RegS] using hl3 7 (by decide) (by decide)

end FPLean.Spikes.Integration
