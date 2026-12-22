import FPLean.Spikes.Integration.Open
import FPLean.Kernels.TorchSum.Proofs.SVE128.Words

/-!
# Phase 2 kit: scalar-ALU, load, store and zeroing rules over `Body.Tr` (untrusted, proved)

`Tr s0 t pc gr vr fl ps` (`Spikes/Body/Steps.lean`): `t` is the base state `s0` except for the named
components. A rule for an instruction that writes memory or `sp` changes the **base state**
(`s0.setMem …`, `s0.withSp …`), so all other rules apply unchanged after a store.
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-! ## Stepping -/

/-- One base instruction: `bstep h, hc, k, i` runs instruction `k` (decoded as `i`) from `h : Tr …`
with `hc : ∀ k < _, fetchWord s0.mem (pcAt base k) = some (ws.getD k 0)`. -/
macro "bstep " h:term ", " hc:term ", " k:term ", " i:term : tactic =>
  `(tactic| refine reach_base (inst := $i) (Tr.run $h) (fetch_tr $h ($hc $k (by decide))) rfl (by decide)
      (by intro h; cases h) ?_)

/-- One vector `FADD .4S` (trusted extension): `fstep h, hc, k, rm, rn, rd`. -/
macro "fstep " h:term ", " hc:term ", " k:term ", " rm:term ", " rn:term ", " rd:term : tactic =>
  `(tactic| refine StepReachesExt.ext_step (i := .faddV4S $rm $rn $rd) (Tr.run $h)
      (fetch_tr $h ($hc $k (by decide))) (by decide) ?_)

/-- `s0` with stack pointer `v`. -/
def withSp (s : State) (v : BitVec 64) : State := s.writeReg64 .sp v

/-! ## Generic register, flag and vector writes -/

section Rules

variable {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
  {fl : BitVec 32} {ps : PState}

theorem rd64 (h : Tr s0 t pc gr vr fl ps) (n : BitVec 5) (hn : (n == 31#5) = false) :
    t.readReg64 (.gpr n) = gr n := by
  simp only [CpuState.readReg64, hn, Bool.false_eq_true, ↓reduceIte]; exact h.regs n

theorem tr_gp (h : Tr s0 t pc gr vr fl ps) {i : Instr} {d : BitVec 5} {v : BitVec 64}
    (hd : (d == 31#5) = false) (e : execInstPure i t = (t.writeReg64 (.gpr d) v).advancePC) :
    Tr s0 (execInstPure i t) (pc + 4#64) (upd gr d v) vr fl ps := by
  rw [e]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, regs_write _ _ _ hd _ h.regs, h.vregs⟩

theorem tr_ps (h : Tr s0 t pc gr vr fl ps) {i : Instr} {p : PState}
    (e : execInstPure i t = (t.setPState p).advancePC) :
    Tr s0 (execInstPure i t) (pc + 4#64) gr vr fl p := by
  rw [e]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, rfl, h.regs, h.vregs⟩

theorem tr_vr (h : Tr s0 t pc gr vr fl ps) {i : Instr} {d : BitVec 5} {v : BitVec 128}
    (e : execInstPure i t = (t.writeVReg128 d v).advancePC) :
    Tr s0 (execInstPure i t) (pc + 4#64) gr (upd vr d v) fl ps := by
  rw [e]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, h.regs, vregs_write _ _ _ _ h.vregs⟩

/-! ## Scalar ALU -/

theorem awc_add (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64]; bv_omega
theorem awc_sub (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64]; bv_omega
theorem awc32_sub (a b : BitVec 32) : (AddWithCarry32 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry32]; bv_omega

/-- `add xd, xn, #imm`. -/
theorem tr_addI (h : Tr s0 t pc gr vr fl ps) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false := by decide) (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) t) (pc + 4#64)
      (upd gr d (gr n + imm.zeroExtend 64)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) t =
    (t.writeReg64 (.gpr d) (AddWithCarry64 (t.readReg64 (.gpr n)) (imm.zeroExtend 64) false).1).advancePC := rfl
  rw [e, awc_add, rd64 h n hn]

/-- `sub xd, xn, #imm`. -/
theorem tr_subI (h : Tr s0 t pc gr vr fl ps) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false := by decide) (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) t) (pc + 4#64)
      (upd gr d (gr n - imm.zeroExtend 64)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) t =
    (t.writeReg64 (.gpr d) (AddWithCarry64 (t.readReg64 (.gpr n)) (~~~(imm.zeroExtend 64)) true).1).advancePC := rfl
  rw [e, awc_sub, rd64 h n hn]

/-- `mov xd, sp` (`add xd, sp, #0`). -/
theorem tr_movSp (h : Tr s0 t pc gr vr fl ps) (d : BitVec 5) (hd : (d == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false) t) (pc + 4#64)
      (upd gr d s0.sp) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false) t =
    (t.writeReg64 (.gpr d) (AddWithCarry64 t.sp 0#64 false).1).advancePC := rfl
  rw [e, awc_add, h.sp, BitVec.add_zero]

/-- `sub xd, xn, xm`. -/
theorem tr_subR (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hn : (n == 31#5) = false := by decide) (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) t) (pc + 4#64)
      (upd gr d (gr n - gr m)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) t =
    (t.writeReg64 (.gpr d) (AddWithCarry64 (t.readReg64 (.gpr n))
      (~~~(shift64 (t.readReg64 (.gpr m)) .LSL 0)) true).1).advancePC := rfl
  rw [e, awc_sub, rd64 h n hn, rd64 h m hm]; simp [shift64]

/-- `neg xd, xm`. -/
theorem tr_negR (h : Tr s0 t pc gr vr fl ps) (d m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) t) (pc + 4#64)
      (upd gr d (0#64 - gr m)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) t =
    (t.writeReg64 (.gpr d) (AddWithCarry64 0#64
      (~~~(shift64 (t.readReg64 (.gpr m)) .LSL 0)) true).1).advancePC := rfl
  rw [e, awc_sub, rd64 h m hm]; simp [shift64]

/-- `add xd, xn, xm, lsl #sh`, with the reads discharged. -/
theorem tr_addR' (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (sh : Nat) (hsh : sh < 64 := by decide)
    (hd : (d == 31#5) = false := by decide) (hn : (n == 31#5) = false := by decide)
    (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) t) (pc + 4#64)
      (upd gr d (gr n + gr m <<< sh)) vr fl ps :=
  tr_addR h d n m sh hsh hd (rd64 h n hn) (rd64 h m hm)

/-- `mov xd, xm`. -/
theorem tr_movR' (h : Tr s0 t pc gr vr fl ps) (d m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) t) (pc + 4#64)
      (upd gr d (gr m)) vr fl ps := tr_movR h d m hd (rd64 h m hm)

/-- `cmp xn, xm`. -/
theorem tr_cmpR' (h : Tr s0 t pc gr vr fl ps) (n m : BitVec 5) (hn : (n == 31#5) = false := by decide)
    (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) t) (pc + 4#64) gr vr fl
      (subPState (gr n) (gr m)) := tr_cmpR h n m (rd64 h n hn) (rd64 h m hm)

/-- `cmp xn, #imm`. -/
theorem tr_cmpI (h : Tr s0 t pc gr vr fl ps) (n : BitVec 5) (imm : BitVec 12)
    (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) t) (pc + 4#64) gr vr fl
      (subPState (gr n) (imm.zeroExtend 64)) := by
  refine tr_ps h ?_
  have e : execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) t =
    (t.setPState (subPState (t.readReg64 (.gpr n)) (imm.zeroExtend 64))).advancePC := rfl
  rw [e, rd64 h n hn]

/-- `cmp wn, #imm`. -/
theorem tr_cmpIw (h : Tr s0 t pc gr vr fl ps) (n : BitVec 5) (imm : BitVec 12)
    (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) t) (pc + 4#64) gr vr fl
      (subPState ((gr n).truncate 32) (imm.zeroExtend 32)) := by
  refine tr_ps h ?_
  have e : execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) t =
    (t.setPState (subPState ((((t.readReg64 (.gpr n)).truncate 32).zeroExtend 64).truncate 32)
      ((imm.zeroExtend 64).truncate 32))).advancePC := rfl
  rw [e, rd64 h n hn]
  congr 3 <;> (apply BitVec.eq_of_toNat_eq; simp <;> omega)

/-- `sub wd, wn, wm`. -/
theorem tr_subRw (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hn : (n == 31#5) = false := by decide) (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.addSubShift .W32 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) t) (pc + 4#64)
      (upd gr d (((gr n).truncate 32 - (gr m).truncate 32 : BitVec 32).zeroExtend 64)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.addSubShift .W32 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) t =
    (t.writeReg64 (.gpr d) (((((AddWithCarry32 ((((t.readReg64 (.gpr n)).truncate 32).zeroExtend 64).truncate 32)
      (~~~(((shift32 ((((t.readReg64 (.gpr m)).truncate 32).zeroExtend 64).truncate 32) .LSL 0).zeroExtend 64).truncate 32))
      true).1).zeroExtend 64).truncate 32).zeroExtend 64)).advancePC := rfl
  rw [e, awc32_sub, rd64 h n hn, rd64 h m hm]
  congr 2
  simp [shift32]

/-- Bitfield moves (`lsl`, `lsr`, `asr`, `sbfx`, `sxtw`), 64-bit; values by the `bf_*` lemmas. -/
theorem tr_bf (h : Tr s0 t pc gr vr fl ps) (op : BitfieldOp) (d n : BitVec 5) (r s : Nat) {v : BitVec 64}
    (hv : evalBitfield .W64 op (gr d) (gr n) r s = v)
    (hd : (d == 31#5) = false := by decide) (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.bitfield .W64 op (.gpr d) (.gpr n) r s) t) (pc + 4#64)
      (upd gr d v) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.bitfield .W64 op (.gpr d) (.gpr n) r s) t =
    (t.writeReg64 (.gpr d) (evalBitfield .W64 op (t.readReg64 (.gpr d)) (t.readReg64 (.gpr n)) r s)).advancePC := rfl
  rw [e, rd64 h n hn, rd64 h d hd, hv]

/-- `and xd, xn, #mask`. -/
theorem tr_andI (h : Tr s0 t pc gr vr fl ps) (d n : BitVec 5) (mask : BitVec 64)
    (hd : (d == 31#5) = false := by decide) (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) t) (pc + 4#64)
      (upd gr d (gr n &&& mask)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) t =
    (t.writeReg64 (.gpr d) (t.readReg64 (.gpr n) &&& mask)).advancePC := rfl
  rw [e, rd64 h n hn]

/-- `mov xd, #imm` / `mov wd, #imm` (`movz`, no shift). -/
theorem tr_movz (h : Tr s0 t pc gr vr fl ps) (w : RegWidth) (d : BitVec 5) (imm : BitVec 16)
    (hd : (d == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.moveWide w .MOVZ (.gpr d) imm 0) t) (pc + 4#64)
      (upd gr d (imm.zeroExtend 64)) vr fl ps := by
  refine tr_gp h hd ?_
  cases w
  · have e : execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) t =
      (t.writeReg64 (.gpr d) (((imm.zeroExtend 64 <<< 0).truncate 32).zeroExtend 64)).advancePC := rfl
    rw [e]; congr 2; apply BitVec.eq_of_toNat_eq; simp
  · have e : execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) t =
      (t.writeReg64 (.gpr d) (imm.zeroExtend 64 <<< 0)).advancePC := rfl
    rw [e, BitVec.shiftLeft_zero]

/-- `mov wd, wm`. -/
theorem tr_movRw (h : Tr s0 t pc gr vr fl ps) (d m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) t) (pc + 4#64)
      (upd gr d (((gr m).truncate 32).zeroExtend 64)) vr fl ps := by
  refine tr_gp h hd ?_
  show (t.writeReg64 (.gpr d) _).advancePC = _
  congr 2
  simp [evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32, rd64 h m hm,
    show t.readReg64 .xzr = 0#64 from rfl]

/-- `csel xd, xn, xm, cond`. -/
theorem tr_csel (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (c : CondCode)
    (hd : (d == 31#5) = false := by decide) (hn : (n == 31#5) = false := by decide)
    (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) t) (pc + 4#64)
      (upd gr d (if ConditionHolds c ps then gr n else gr m)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) t =
    (t.writeReg64 (.gpr d) (if ConditionHolds c t.pstate then t.readReg64 (.gpr n)
      else t.readReg64 (.gpr m))).advancePC := rfl
  rw [e, rd64 h n hn, rd64 h m hm, h.pst]

/-- `clz xd, xn`. -/
theorem tr_clz (h : Tr s0 t pc gr vr fl ps) (d n : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.dataProc1 .W64 .CLZ (.gpr d) (.gpr n)) t) (pc + 4#64)
      (upd gr d (BitVec.ofNat 64 (countLeadingZeros (gr n)))) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.dataProc1 .W64 .CLZ (.gpr d) (.gpr n)) t =
    (t.writeReg64 (.gpr d) (BitVec.ofNat 64 (countLeadingZeros (t.readReg64 (.gpr n))))).advancePC := rfl
  rw [e, rd64 h n hn]

/-- `lsl xd, xn, xm`. -/
theorem tr_lslv (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hn : (n == 31#5) = false := by decide) (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m)) t) (pc + 4#64)
      (upd gr d (gr n <<< ((gr m).toNat % 64))) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m)) t =
    (t.writeReg64 (.gpr d) (t.readReg64 (.gpr n) <<< ((t.readReg64 (.gpr m)).toNat % 64))).advancePC := rfl
  rw [e, rd64 h n hn, rd64 h m hm]

/-- `lsl wd, wn, wm`. -/
theorem tr_lslvw (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (hd : (d == 31#5) = false := by decide)
    (hn : (n == 31#5) = false := by decide) (hm : (m == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.dataProc2 .W32 .LSLV (.gpr d) (.gpr n) (.gpr m)) t) (pc + 4#64)
      (upd gr d (((gr n).truncate 32 <<< (((gr m).truncate 32).toNat % 32) : BitVec 32).zeroExtend 64)) vr fl ps := by
  refine tr_gp h hd ?_
  have e : execInstPure (.dataProc2 .W32 .LSLV (.gpr d) (.gpr n) (.gpr m)) t =
    (t.writeReg64 (.gpr d) ((((((((t.readReg64 (.gpr n)).truncate 32).zeroExtend 64).truncate 32) <<<
      ((((((t.readReg64 (.gpr m)).truncate 32).zeroExtend 64).truncate 32) : BitVec 32).toNat % 32) :
        BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64)).advancePC := rfl
  rw [e, rd64 h n hn, rd64 h m hm]; congr 2; simp

/-- `b.cond`, any condition. -/
theorem tr_bc (h : Tr s0 t pc gr vr fl ps) (c : CondCode) (off : BitVec 64) :
    Tr s0 (execInstPure (.bCond c off) t)
      (if ConditionHolds c ps then pc + off else pc + 4#64) gr vr fl ps := by
  show Tr s0 (if ConditionHolds c t.pstate then t.setPC (t.pc + off) else t.advancePC) _ gr vr fl ps
  rw [h.pst]
  split
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
    show t.pc + _ = _; rw [h.pc]
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
    show t.pc + 4#64 = _; rw [h.pc]

/-- `movi vd.2s, #0`. -/
theorem tr_moviD (h : Tr s0 t pc gr vr fl ps) (d : BitVec 5) :
    Tr s0 (execInstPure (.simdImmShift false false 0#4 0#3 0#5 0#5 d) t) (pc + 4#64) gr
      (upd vr d 0#128) fl ps := tr_vr h (by simp [execInstPure])

end Rules

/-! ## Values of the bitfield moves -/

theorem bf_lsl (d x : BitVec 64) (k : Nat) (h0 : 0 < k) (hk : k < 64) :
    evalBitfield .W64 .UBFM d x (64 - k) (63 - k) = x <<< k := by
  interval_cases k <;> rfl

theorem bf_lsr (d x : BitVec 64) (k : Nat) (hk : k < 64) :
    evalBitfield .W64 .UBFM d x k 63 = x >>> k := by
  interval_cases k <;> rfl

theorem bf_asr (d x : BitVec 64) (k : Nat) (hk : k < 64) :
    evalBitfield .W64 .SBFM d x k 63 = x.sshiftRight k := by
  interval_cases k <;> rfl

/-! ## Values on `BitVec.ofNat` -/

theorem toNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem shlN (n k : Nat) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]

theorem ushrN {n k : Nat} (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat64 h, Nat.shiftRight_eq_div_pow,
    toNat64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem msbN {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).msb = false := by
  rw [BitVec.msb_eq_decide, toNat64 (by omega)]; simp; omega

theorem sshrN {n k : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).sshiftRight k = BitVec.ofNat 64 (n / 2 ^ k) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (msbN h), ushrN (by omega)]

theorem subN {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [ofNat_add]; congr 1; omega
  rw [this, BitVec.add_sub_cancel]

theorem truncN {n : Nat} (h : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem trunc32N (n : Nat) : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem zext32N {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- `sbfx xd, xn, #lo, #(32 - lo)` / `sxtw xd, wn` (`lo = 0`) of a value below `2^31`. -/
theorem bf_sbfm31 (d : BitVec 64) {n lo : Nat} (h : n < 2 ^ 31) (hlo : lo ≤ 2) :
    evalBitfield .W64 .SBFM d (BitVec.ofNat 64 n) lo 31 = BitVec.ofNat 64 (n / 2 ^ lo) := by
  have hb : (BitVec.ofNat 64 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_lt_two_pow h, Bool.and_false]
  have hb' : (BitVec.ofNat 64 n)[31] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact hb
  have key : ∀ k, k ≤ 2 → (BitVec.ofNat 64 n >>> k) &&& BitVec.ofNat 64 (2 ^ (32 - k) - 1) =
      BitVec.ofNat 64 (n / 2 ^ k) := by
    intro k hk
    rw [ushrN (by omega)]
    have h1 : n / 2 ^ k < 2 ^ (32 - k) := by
      interval_cases k <;> simp <;> omega
    have h2 : 2 ^ (32 - k) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, toNat64 (by omega), toNat64 (by omega), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt h1]
  interval_cases lo
  · have := key 0 (by omega)
    simp [evalBitfield, hb'] at this ⊢; exact this
  · have := key 1 (by omega)
    simp [evalBitfield, hb'] at this ⊢; exact this
  · have := key 2 (by omega)
    simp [evalBitfield, hb'] at this ⊢; exact this

/-! ## Signed compares on `BitVec.ofNat` -/

theorem sltN {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  have := sle_ofNat hy hx
  rw [← Bool.not_not (BitVec.slt _ _), ← BitVec.sle_eq_not_slt, this]
  by_cases h : x < y <;> simp [h]; omega

theorem cond_le {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    ConditionHolds .LE (subPState (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x ≤ y) := by
  rw [conditionHolds_LE_subPState, sle_ofNat hx hy]
theorem cond_lt {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    ConditionHolds .LT (subPState (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x < y) := by
  rw [conditionHolds_LT_subPState, sltN hx hy]
theorem cond_gt {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    ConditionHolds .GT (subPState (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (y < x) := by
  rw [conditionHolds_GT_subPState, sltN hy hx]
theorem cond_ge {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    ConditionHolds .GE (subPState (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (y ≤ x) := by
  rw [conditionHolds_GE_subPState, sle_ofNat hy hx]

end FPLean.Kernels.SVE128
