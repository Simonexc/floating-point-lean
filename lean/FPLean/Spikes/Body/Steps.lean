-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Spec

/-!
# Spike A: one-instruction rules on the full state (untrusted, proved)

A full-state invariant `Tr` (as `Spikes/SveTail/Block.lean`, without the predicate register) and
one rule per instruction form of the loop body: `ldp q` (offset), `ldur q`, `add x0, #imm`, vector
`FADD .4S` (trusted extension), `cmp x0, x5`, `b.ne`. Each rule is generic in its register fields
and offset, so the 17 body steps use six rules.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.Body

open AsmCore Arm64 FPLean.Trusted FPLean.Spikes.SveTail

variable {OsExt VmExt : Type}

/-- `t` is `s0` except for `pc`, the general registers `gr`, the SIMD registers `vr`,
    `FPSR = FPSR₀ ||| fl` and `NZCV = ps`. -/
structure Tr (s0 t : CpuState OsExt VmExt) (pc : BitVec 64) (gr : BitVec 5 → BitVec 64)
    (vr : BitVec 5 → BitVec 128) (fl : BitVec 32) (ps : PState) : Prop where
  run : t.status = .Running
  pc : t.pc = pc
  mem : t.mem = s0.mem
  os : t.os = s0.os
  tp : t.tpidrEl0 = s0.tpidrEl0
  ex : t.exclFails = s0.exclFails
  dit : t.dit = s0.dit
  sp : t.sp = s0.sp
  vl : t.sve.vlLen = s0.sve.vlLen
  fpsr : t.fpsr = s0.fpsr ||| fl
  pst : t.pstate = ps
  regs : ∀ i, t.regs.read i = gr i
  vregs : ∀ i, t.vregs.read i = vr i

theorem Tr.pc_eq {s0 t : CpuState OsExt VmExt} {pc pc' : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (e : pc = pc') : Tr s0 t pc' gr vr fl ps := e ▸ h

theorem tr_init (s : CpuState OsExt VmExt) (h : s.status = .Running) :
    Tr s s s.pc s.regs.read s.vregs.read 0#32 s.pstate :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Decoded forms -/

def iLdp (vt1 vt2 : BitVec 5) (off : BitVec 64) : Instr := .ldpSimd .Q128 vt1 vt2 (.Offset (.gpr 0#5) off)
def iLdur (vt : BitVec 5) (off : BitVec 64) : Instr := .ldrSimd .Q128 vt (.UnscaledOffset (.gpr 0#5) off)
def iAdd80 : Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x080#12 false
def iCmp : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 5#5) .LSL 0
def iBne : Instr := .bCond .NE 0xffffffffffffffc0#64

theorem iLdp_ns (vt1 vt2 : BitVec 5) (off : BitVec 64) : iLdp vt1 vt2 off ≠ .system false 0#16 := by
  intro h; cases h
theorem iLdur_ns (vt : BitVec 5) (off : BitVec 64) : iLdur vt off ≠ .system false 0#16 := by
  intro h; cases h
theorem iAdd80_ns : iAdd80 ≠ .system false 0#16 := by intro h; cases h
theorem iCmp_ns : iCmp ≠ .system false 0#16 := by intro h; cases h
theorem iBne_ns : iBne ≠ .system false 0#16 := by intro h; cases h

/-! ## Rules -/

theorem tr_succ {s0 t : CpuState OsExt VmExt} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} (h : Tr s0 t pc gr vr fl ps) :
    t.pc + 4#64 = pc + 4#64 := by rw [h.pc]

theorem vregs_write (t : CpuState OsExt VmExt) (vr : BitVec 5 → BitVec 128) (j : BitVec 5)
    (v : BitVec 128) (h : ∀ i, t.vregs.read i = vr i) :
    ∀ i, (t.writeVReg128 j v).vregs.read i = upd vr j v i := by
  intro i
  show (if i = j then v else t.vregs.regs i) = _
  unfold upd; split
  · rfl
  · exact h i

theorem tr_ldp [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (vt1 vt2 : BitVec 5) (off : BitVec 64)
    (hc1 : s0.mem.canRead (gr 0#5 + off) 16 = true)
    (hc2 : s0.mem.canRead (gr 0#5 + off + 16#64) 16 = true) :
    Tr s0 (execInstPure (iLdp vt1 vt2 off) t) (pc + 4#64) gr
      (upd (upd vr vt1 (s0.mem.read128 (gr 0#5 + off))) vt2 (s0.mem.read128 (gr 0#5 + off + 16#64)))
      fl ps := by
  have hx : t.readReg64 (.gpr 0#5) = gr 0#5 := h.regs 0#5
  have e : execInstPure (iLdp vt1 vt2 off) t =
      ((t.writeVReg128 vt1 (t.mem.read128 (gr 0#5 + off))).writeVReg128 vt2
        (t.mem.read128 (gr 0#5 + off + 16#64))).advancePC := by
    show (if !checkAddrSPAligned t _ then _ else _) = _
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [evalAddrMode, hx, h.mem, hc1, hc2, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  rw [e, h.mem]
  refine ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, ?_⟩
  exact vregs_write _ _ _ _ (vregs_write _ _ _ _ h.vregs)

theorem tr_ldur [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (vt : BitVec 5) (off : BitVec 64)
    (hc : s0.mem.canRead (gr 0#5 + off) 16 = true) :
    Tr s0 (execInstPure (iLdur vt off) t) (pc + 4#64) gr
      (upd vr vt (s0.mem.read128 (gr 0#5 + off))) fl ps := by
  have hx : t.readReg64 (.gpr 0#5) = gr 0#5 := h.regs 0#5
  have e : execInstPure (iLdur vt off) t = (t.writeVReg128 vt (t.mem.read128 (gr 0#5 + off))).advancePC := by
    show (if !checkAddrSPAligned t _ then _ else _) = _
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [evalAddrMode, hx, h.mem, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [e, h.mem]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs,
    vregs_write _ _ _ _ h.vregs⟩

theorem tr_add80 [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) :
    Tr s0 (execInstPure iAdd80 t) (pc + 4#64) (upd gr 0#5 (gr 0#5 + 0x80#64)) vr fl ps := by
  have e : execInstPure iAdd80 t =
      (t.writeReg64 (.gpr 0#5) (AddWithCarry64 (t.readReg64 (.gpr 0#5)) 0x80#64 false).1).advancePC :=
    rfl
  have hx : t.readReg64 (.gpr 0#5) = gr 0#5 := h.regs 0#5
  have ha : (AddWithCarry64 (gr 0#5) 0x80#64 false).1 = gr 0#5 + 0x80#64 := by
    simp [AddWithCarry64]
    bv_omega
  rw [e, hx, ha]
  refine ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, ?_, h.vregs⟩
  intro i
  show (if i = 0#5 then _ else t.regs.read i) = _
  unfold upd; split <;> simp_all [h.regs]

theorem tr_fadd [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (rm rn rd : BitVec 5) :
    Tr s0 (execExt (.faddV4S rm rn rd) t) (pc + 4#64)
      (gr) (upd vr rd (FPLean.Spikes.VSum.faddV4SResult (vr rn) (vr rm)))
      (fl ||| FPLean.Spikes.VSum.faddV4SFlags (vr rn) (vr rm)) ps := by
  have hn : t.readVReg128 rn = vr rn := h.vregs rn
  have hm : t.readVReg128 rm = vr rm := h.vregs rm
  show Tr s0 (execFaddV4S rm rn rd t) _ _ _ _ _
  unfold execFaddV4S
  simp only [hn, hm]
  refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, ?_, h.pst, h.regs, ?_⟩
  · show t.pc + 4#64 = _; rw [h.pc]
  · show t.fpsr ||| _ = _
    rw [h.fpsr, BitVec.or_assoc]
    rfl
  · exact vregs_write _ _ _ _ h.vregs

theorem shiftVal_lsl0 (v : BitVec 64) : shiftVal .W64 v .LSL 0 = v := by
  simp [shiftVal, shift64]

theorem tr_cmp [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) :
    Tr s0 (execInstPure iCmp t) (pc + 4#64) gr vr fl (AtomSep.subPState (gr 0#5) (gr 5#5)) := by
  have e : execInstPure iCmp t =
      (t.setPState (AtomSep.subPState (t.readReg64 (.gpr 0#5)) (t.readReg64 (.gpr 5#5)))).advancePC := by
    simp only [iCmp, execInstPure, execAddSubShift, shiftVal_lsl0]
    rfl
  have h0 : t.readReg64 (.gpr 0#5) = gr 0#5 := h.regs 0#5
  have h5 : t.readReg64 (.gpr 5#5) = gr 5#5 := h.regs 5#5
  rw [e, h0, h5]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, rfl, h.regs, h.vregs⟩

theorem tr_bcond [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (off : BitVec 64) (h : Tr s0 t pc gr vr fl ps) :
    Tr s0 (execInstPure (.bCond .NE off) t)
      (if ConditionHolds .NE ps then pc + off else pc + 4#64) gr vr fl ps := by
  show Tr s0 (if ConditionHolds .NE t.pstate then t.setPC (t.pc + off) else t.advancePC) _ gr vr fl ps
  rw [h.pst]
  split
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
    show t.pc + _ = _; rw [h.pc]
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
    show t.pc + 4#64 = _; rw [h.pc]

/-! ## Stepping `StepReachesExt` -/

theorem fetch_of_tr {s0 t : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} {k : Nat}
    (h : Tr s0 t (pcAt base k) gr vr fl ps) (hc : BodyCode s0.mem base) (hk : k < 17) :
    fetchWord t.mem t.pc = some (bodyWords[k]'(bodyWords_length ▸ hk)) := by
  rw [h.mem, h.pc]; exact hc k hk

end FPLean.Spikes.Body
