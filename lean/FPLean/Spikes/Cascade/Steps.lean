-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Cascade.Spec
import FPLean.Spikes.Body.Steps
import FPLean.Spikes.Cascade.Model

/-!
# Spike B: one-instruction rules for the promotion block (untrusted, proved)

In addition to `Body.Steps` (`Tr`, vector `FADD`, `b.ne`): `movi vd.4s, #0`, `mov vd.16b, vn.16b`
(`orr`), `tst xn, xm` (`ands xzr`), `b`; and `tr_fold`, one vector `FADD` of a level fold stated on
model values (operands `accV x d k`, `accV x s k`; result `accV x (addVec d s) k`), so that the
register function carried by `Tr` holds model terms only and does not grow with the number of
steps (`tr_movV'` likewise for register moves).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.Cascade

open AsmCore Arm64 FPLean.Trusted FPLean.Spikes.SveTail FPLean.Spikes.Body

variable {OsExt VmExt : Type}

def iMovi0 (d : BitVec 5) : Instr := .simdImmShift true false 0x0#4 0x0#3 0x00#5 0x00#5 d
def iMovV (n d : BitVec 5) : Instr := .simdThreeSame true false 0x2#2 n 0x03#5 n d
def iTst (n m : BitVec 5) : Instr := .logicalShift .W64 .ANDS .xzr (.gpr n) (.gpr m) .LSL 0

theorem iMovi0_ns (d : BitVec 5) : iMovi0 d ≠ .system false 0#16 := by intro h; cases h
theorem iMovV_ns (n d : BitVec 5) : iMovV n d ≠ .system false 0#16 := by intro h; cases h
theorem iTst_ns (n m : BitVec 5) : iTst n m ≠ .system false 0#16 := by intro h; cases h
theorem b_ns (off : BitVec 64) : Instr.b off ≠ .system false 0#16 := by intro h; cases h

theorem exec_movi0 [VmMeta VmExt] (d : BitVec 5) (t : CpuState OsExt VmExt) :
    execInstPure (iMovi0 d) t = (t.writeVReg128 d 0#128).advancePC := by
  simp [iMovi0, execInstPure]

theorem exec_movV [VmMeta VmExt] (n d : BitVec 5) (t : CpuState OsExt VmExt) :
    execInstPure (iMovV n d) t = (t.writeVReg128 d (t.readVReg128 n)).advancePC := by
  simp [iMovV, execInstPure]

theorem exec_tst [VmMeta VmExt] (n m : BitVec 5) (t : CpuState OsExt VmExt) :
    execInstPure (iTst n m) t =
      (t.setPState (AtomSep.logicalPState (t.readReg64 (.gpr n) &&& t.readReg64 (.gpr m)))).advancePC := by
  simp only [iTst, execInstPure, execLogicalShift, evalLogical, shiftVal_lsl0]
  rfl

theorem tr_movi0 [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (d : BitVec 5) :
    Tr s0 (execInstPure (iMovi0 d) t) (pc + 4#64) gr (upd vr d 0#128) fl ps := by
  rw [exec_movi0]
  exact ⟨h.run, by show t.pc + 4#64 = _; rw [h.pc], h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl,
    h.fpsr, h.pst, h.regs, vregs_write _ _ _ _ h.vregs⟩

theorem tr_movV [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (n d : BitVec 5) :
    Tr s0 (execInstPure (iMovV n d) t) (pc + 4#64) gr (upd vr d (vr n)) fl ps := by
  rw [exec_movV, show t.readVReg128 n = vr n from h.vregs n]
  exact ⟨h.run, by show t.pc + 4#64 = _; rw [h.pc], h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl,
    h.fpsr, h.pst, h.regs, vregs_write _ _ _ _ h.vregs⟩

theorem tr_tst [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (n m : BitVec 5) (hn : t.readReg64 (.gpr n) = gr n)
    (hm : t.readReg64 (.gpr m) = gr m) :
    Tr s0 (execInstPure (iTst n m) t) (pc + 4#64) gr vr fl
      (AtomSep.logicalPState (gr n &&& gr m)) := by
  rw [exec_tst, hn, hm]
  exact ⟨h.run, by show t.pc + 4#64 = _; rw [h.pc], h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl,
    h.fpsr, rfl, h.regs, h.vregs⟩

theorem tr_b [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (off : BitVec 64) :
    Tr s0 (execInstPure (.b off) t) (pc + off) gr vr fl ps := by
  show Tr s0 (t.setPC (t.pc + off)) _ gr vr fl ps
  exact ⟨h.run, by show t.pc + off = _; rw [h.pc], h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl,
    h.fpsr, h.pst, h.regs, h.vregs⟩

theorem tr_movV' [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (n d : BitVec 5) (v : BitVec 128) (hv : vr n = v) :
    Tr s0 (execInstPure (iMovV n d) t) (pc + 4#64) gr (upd vr d v) fl ps := by
  have := tr_movV h n d
  rwa [hv] at this

/-- Flags of the vector `FADD` on accumulator `k` of the fold `d + s`. -/
def colF (x : Nat → BitVec 32) (d s : List TorchSum.SumTree) (k : Nat) : BitVec 32 :=
  colFoldFlags x d s (4 * k) ||| colFoldFlags x d s (4 * k + 1) ||| colFoldFlags x d s (4 * k + 2) |||
    colFoldFlags x d s (4 * k + 3)

/-- One vector `FADD` of a level fold, on model values. -/
theorem tr_fold [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (rm rn rd : BitVec 5) (x : Nat → BitVec 32)
    (d s : List TorchSum.SumTree) (k : Nat) (hd : d.length = 32) (hs : s.length = 32) (hk : k < 8)
    (hA : vr rn = accV x d k) (hB : vr rm = accV x s k) :
    Tr s0 (execExt (.faddV4S rm rn rd) t) (pc + 4#64) gr
      (upd vr rd (accV x (TorchSum.addVec d s) k)) (fl ||| colF x d s k) ps := by
  have h' := tr_fadd h rm rn rd
  obtain ⟨e1, e2⟩ := fadd_fold x d s k hd hs hk
  rw [hA, hB, e1, e2] at h'
  exact h'

theorem fold_flags' (x : Nat → BitVec 32) (d s : List TorchSum.SumTree) (f : BitVec 32) :
    f ||| colF x d s 0 ||| colF x d s 1 ||| colF x d s 2 ||| colF x d s 3 ||| colF x d s 4 |||
      colF x d s 5 ||| colF x d s 6 ||| colF x d s 7 = f ||| foldFlags x d s := by
  rw [foldFlags_explicit]
  simp only [colF, Nat.reduceMul, Nat.reduceAdd, BitVec.zero_or]
  ac_rfl

/-- The level-3 fold's order (accumulator 7 first). -/
theorem fold_flags_7 (x : Nat → BitVec 32) (d s : List TorchSum.SumTree) (f : BitVec 32) :
    f ||| colF x d s 7 ||| colF x d s 0 ||| colF x d s 1 ||| colF x d s 2 ||| colF x d s 3 |||
      colF x d s 4 ||| colF x d s 5 ||| colF x d s 6 = f ||| foldFlags x d s := by
  rw [← fold_flags']
  ac_rfl

theorem fetchP {s0 t : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} {k : Nat}
    (h : Tr s0 t (pcAt base k) gr vr fl ps) (hc : PromCode s0.mem base) (hk : k < 44) :
    fetchWord t.mem t.pc = some (promWords[k]'(promWords_length ▸ hk)) := by
  rw [h.mem, h.pc]; exact hc.1 k hk

theorem fetchZ {s0 t : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} {k : Nat}
    (h : Tr s0 t (pcAt base (173 + k)) gr vr fl ps) (hc : PromCode s0.mem base) (hk : k < 9) :
    fetchWord t.mem t.pc = some (zl1Words[k]'(zl1Words_length ▸ hk)) := by
  rw [h.mem, h.pc]; exact hc.2 k hk

end FPLean.Spikes.Cascade
