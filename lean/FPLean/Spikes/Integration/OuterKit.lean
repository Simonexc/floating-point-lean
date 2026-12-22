-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Shape

/-!
# Integration skeleton, item 3 (stretch): memory and instruction rules for the outer block step (untrusted, proved)

* 16-byte stores (`write128`): permissions kept, bytes outside the 16 written unchanged, read-back;
* the frame is writable and readable (`canWrite`/`canRead` from `MemOK.frameRW`);
* one rule per new instruction form of `0x150–0x17c`, `0x1c4–0x1cc` and `0x280–0x28c`, in the
  register-file style of `Body.Tr`: `add` (shifted register), `orr` (`mov x, x`), `nop`, `ldp q`
  from `sp`, `b.ge`; and `stp q` to `sp` as a state equation (it changes memory, which `Body.Tr`
  keeps fixed: the region proofs restart `Tr` after the two stores).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail AtomSep

/-! ## 16-byte stores -/

set_option maxRecDepth 10000 in
theorem leBytes128_read (v : BitVec 128) (b : Nat → BitVec 8)
    (hb : ∀ k, k < 16 → b k = (leBytes128 v).getD k 0#8) :
    ((b 15 ++ b 14 ++ b 13 ++ b 12 ++ b 11 ++ b 10 ++ b 9 ++ b 8) ++
      (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0)) = v := by
  simp only [hb _ (by decide : (0:Nat) < 16), hb _ (by decide : (1:Nat) < 16), hb _ (by decide : (2:Nat) < 16),
    hb _ (by decide : (3:Nat) < 16), hb _ (by decide : (4:Nat) < 16), hb _ (by decide : (5:Nat) < 16),
    hb _ (by decide : (6:Nat) < 16), hb _ (by decide : (7:Nat) < 16), hb _ (by decide : (8:Nat) < 16),
    hb _ (by decide : (9:Nat) < 16), hb _ (by decide : (10:Nat) < 16), hb _ (by decide : (11:Nat) < 16),
    hb _ (by decide : (12:Nat) < 16), hb _ (by decide : (13:Nat) < 16), hb _ (by decide : (14:Nat) < 16),
    hb _ (by decide : (15:Nat) < 16)]
  simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs
  all_goals simp (disch := omega) only [decide_eq_true, Bool.true_and, Nat.zero_add]
  all_goals (congr 1; omega)

theorem w128_point (m : Memory) (a0 : BitVec 64) (v : BitVec 128) (a : BitVec 64) :
    if _h : (a - a0).toNat < 16 then
      (m.write128 a0 v).read8 a = (leBytes128 v).getD (a - a0).toNat 0#8 ∧
        (m.write128 a0 v).isLazyFree a = false
    else (m.write128 a0 v).cells a = m.cells a := by
  have hl : (leBytes128 v).length = 16 := by simp [leBytes128, leBytes64]
  have := writeBytes_pointwise_core m a0 (leBytes128 v) (by rw [hl]; decide) a
  rw [write128_eq_writeBytes_core]
  split
  · rename_i h
    have h' : (a - a0).toNat < (leBytes128 v).length := by rw [hl]; exact h
    simp only [h', ↓reduceDIte] at this
    refine ⟨?_, this.2⟩
    rw [this.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
    rfl
  · rename_i h
    have h' : ¬ (a - a0).toNat < (leBytes128 v).length := by rw [hl]; exact h
    simp only [h', ↓reduceDIte] at this
    exact this

theorem w128_perm (m : Memory) (a0 : BitVec 64) (v : BitVec 128) (a : BitVec 64) :
    (m.write128 a0 v).perm a = m.perm a := by
  rw [write128_eq_writeBytes_core, perm_writeBytes_core]

theorem w128_out {m : Memory} {a0 a : BitVec 64} (v : BitVec 128) (h : ¬ (a - a0).toNat < 16) :
    (m.write128 a0 v).cells a = m.cells a := by
  have := w128_point m a0 v a
  simp only [h, ↓reduceDIte] at this
  exact this

theorem read8_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Mem.read8, h]

theorem read128_bytes (m : Memory) (a0 : BitVec 64) : m.read128 a0 =
    (m.read8 (a0 + BitVec.ofNat 64 15) ++ m.read8 (a0 + BitVec.ofNat 64 14) ++
      m.read8 (a0 + BitVec.ofNat 64 13) ++ m.read8 (a0 + BitVec.ofNat 64 12) ++
      m.read8 (a0 + BitVec.ofNat 64 11) ++ m.read8 (a0 + BitVec.ofNat 64 10) ++
      m.read8 (a0 + BitVec.ofNat 64 9) ++ m.read8 (a0 + BitVec.ofNat 64 8)) ++
    (m.read8 (a0 + BitVec.ofNat 64 7) ++ m.read8 (a0 + BitVec.ofNat 64 6) ++
      m.read8 (a0 + BitVec.ofNat 64 5) ++ m.read8 (a0 + BitVec.ofNat 64 4) ++
      m.read8 (a0 + BitVec.ofNat 64 3) ++ m.read8 (a0 + BitVec.ofNat 64 2) ++
      m.read8 (a0 + BitVec.ofNat 64 1) ++ m.read8 (a0 + BitVec.ofNat 64 0)) := by
  simp only [Mem.read128, Mem.read64, BitVec.add_assoc, BitVec.reduceAdd]

theorem sub_self_add (a0 : BitVec 64) (k : Nat) : (a0 + BitVec.ofNat 64 k - a0) = BitVec.ofNat 64 k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem w128_read128 (m : Memory) (a0 : BitVec 64) (v : BitVec 128) :
    (m.write128 a0 v).read128 a0 = v := by
  have hb : ∀ k, k < 16 → (m.write128 a0 v).read8 (a0 + BitVec.ofNat 64 k) =
      (leBytes128 v).getD k 0#8 := by
    intro k hk
    have hk' : (a0 + BitVec.ofNat 64 k - a0).toNat = k := by
      rw [sub_self_add, BitVec.toNat_ofNat]; omega
    have := w128_point m a0 v (a0 + BitVec.ofNat 64 k)
    simp only [hk', hk, ↓reduceDIte] at this
    exact this.1
  rw [read128_bytes]
  exact leBytes128_read v (fun k => (m.write128 a0 v).read8 (a0 + BitVec.ofNat 64 k)) hb

/-- A read of `n ≤ 16` bytes far from a store is unchanged (bytes by bytes). -/
theorem read8_w128_far {m : Memory} {a0 a : BitVec 64} (v : BitVec 128)
    (h : ¬ (a - a0).toNat < 16) : (m.write128 a0 v).read8 a = m.read8 a :=
  read8_of_cells (w128_out v h)

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ k, k < 8 → m'.read8 (a + BitVec.ofNat 64 k) = m.read8 (a + BitVec.ofNat 64 k)) :
    m'.read64 a = m.read64 a := by
  simp only [Mem.read64]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ k, k < 16 → m'.read8 (a + BitVec.ofNat 64 k) = m.read8 (a + BitVec.ofNat 64 k)) :
    m'.read128 a = m.read128 a := by
  simp only [Mem.read128]
  rw [read64_congr (m := m) (m' := m') (fun k hk => h k (by omega))]
  rw [read64_congr (m := m) (m' := m') (a := a + 8#64) (fun k hk => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h (8 + k) (by omega))]

theorem metaReadable_eq (m : Memory) (a : BitVec 64) : m.metaReadable a = !m.isLazyFree a := by
  unfold Mem.metaReadable Mem.isLazyFree
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

/-! ## The frame: writable and readable -/

theorem allPerm_of {m : Memory} {q : Option Perm → Bool} :
    ∀ (n : Nat) (a : BitVec 64), (∀ k, k < n → q (m.perm (a + BitVec.ofNat 64 k)) = true) →
      m.allPerm q a n = true := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro a h
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih _ fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 1 k]; exact this

theorem allMeta_of {m : Memory} :
    ∀ (n : Nat) (a : BitVec 64), (∀ k, k < n → m.metaReadable (a + BitVec.ofNat 64 k) = true) →
      m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro a h
    simp only [Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih _ fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 1 k]; exact this

theorem frame_at (E : Env) {j : Nat} (hj : j < 176) : E.frame (E.spF + BitVec.ofNat 64 j) := by
  show ((E.spF + BitVec.ofNat 64 j) - E.spF).toNat < 176
  rw [sub_self_add, BitVec.toNat_ofNat]; omega

theorem frame_canWrite {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m)
    (j : Nat) (hj : j + 16 ≤ 176) : m.canWrite (E.spF + BitVec.ofNat 64 j) 16 = true := by
  apply allPerm_of
  intro k hk
  have := (hm.frameRW _ (frame_at E (j := j + k) (by omega))).1
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, this]
  rfl

theorem frame_canRead {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m)
    (j : Nat) (hj : j + 16 ≤ 176) : m.canRead (E.spF + BitVec.ofNat 64 j) 16 = true := by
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

/-! ## Instruction rules -/

section Rules

variable {OsExt VmExt : Type}

theorem regs_write [VmMeta VmExt] (t : CpuState OsExt VmExt) (gr : BitVec 5 → BitVec 64) (d : BitVec 5)
    (hd : (d == 31#5) = false) (v : BitVec 64) (h : ∀ i, t.regs.read i = gr i) :
    ∀ i, (t.writeReg64 (.gpr d) v).regs.read i = upd gr d v i := by
  intro i
  simp only [CpuState.writeReg64, hd, Bool.false_eq_true, ↓reduceIte]
  show (if i = d then v else t.regs.read i) = _
  unfold upd; split <;> simp_all

theorem tr_addR [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (d n m : BitVec 5) (sh : Nat) (hsh : sh < 64) (hd : (d == 31#5) = false)
    (hn : t.readReg64 (.gpr n) = gr n) (hm : t.readReg64 (.gpr m) = gr m) :
    Tr s0 (execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) t) (pc + 4#64)
      (upd gr d (gr n + gr m <<< sh)) vr fl ps := by
  have e : execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) t =
      (t.writeReg64 (.gpr d) (AddWithCarry64 (t.readReg64 (.gpr n))
        (shift64 (t.readReg64 (.gpr m)) .LSL sh) false).1).advancePC := rfl
  have ha : ∀ a b : BitVec 64, (AddWithCarry64 a b false).1 = a + b := by
    intro a b; simp [AddWithCarry64]; bv_omega
  have hs : ∀ a : BitVec 64, shift64 a .LSL sh = a <<< sh := by
    intro a; simp [shift64, Nat.mod_eq_of_lt hsh]
  rw [e, hn, hm, hs, ha]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, regs_write _ _ _ hd _ h.regs, h.vregs⟩

theorem tr_movR [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : t.readReg64 (.gpr m) = gr m) :
    Tr s0 (execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) t) (pc + 4#64)
      (upd gr d (gr m)) vr fl ps := by
  have e : execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) t =
      (t.writeReg64 (.gpr d) (0#64 ||| t.readReg64 (.gpr m))).advancePC := by
    simp only [execInstPure, execLogicalShift, evalLogical, shiftVal_lsl0]
    rfl
  rw [e, hm, BitVec.zero_or]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, regs_write _ _ _ hd _ h.regs, h.vregs⟩

theorem tr_cmpR [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (n m : BitVec 5) (hn : t.readReg64 (.gpr n) = gr n)
    (hm : t.readReg64 (.gpr m) = gr m) :
    Tr s0 (execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) t) (pc + 4#64) gr vr fl
      (AtomSep.subPState (gr n) (gr m)) := by
  have e : execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) t =
      (t.setPState (AtomSep.subPState (t.readReg64 (.gpr n)) (t.readReg64 (.gpr m)))).advancePC := by
    simp only [execInstPure, execAddSubShift, shiftVal_lsl0]
    rfl
  rw [e, hn, hm]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, rfl, h.regs, h.vregs⟩

theorem tr_nop [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) : Tr s0 (execInstPure .nop t) (pc + 4#64) gr vr fl ps :=
  ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩

theorem tr_bge [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (off : BitVec 64) (h : Tr s0 t pc gr vr fl ps) :
    Tr s0 (execInstPure (.bCond .GE off) t)
      (if ConditionHolds .GE ps then pc + off else pc + 4#64) gr vr fl ps := by
  show Tr s0 (if ConditionHolds .GE t.pstate then t.setPC (t.pc + off) else t.advancePC) _ gr vr fl ps
  rw [h.pst]
  split
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
    show t.pc + _ = _; rw [h.pc]
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩
    show t.pc + 4#64 = _; rw [h.pc]

theorem tr_ldpSP [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr fl ps) (vt1 vt2 : BitVec 5) (off : BitVec 64) (hal : s0.spAligned = true)
    (hc1 : s0.mem.canRead (s0.sp + off) 16 = true)
    (hc2 : s0.mem.canRead (s0.sp + off + 16#64) 16 = true) :
    Tr s0 (execInstPure (.ldpSimd .Q128 vt1 vt2 (.Offset .sp off)) t) (pc + 4#64) gr
      (upd (upd vr vt1 (s0.mem.read128 (s0.sp + off))) vt2 (s0.mem.read128 (s0.sp + off + 16#64)))
      fl ps := by
  have hal' : t.spAligned = true := by unfold CpuState.spAligned at *; rw [h.sp]; exact hal
  have e : execInstPure (.ldpSimd .Q128 vt1 vt2 (.Offset .sp off)) t =
      ((t.writeVReg128 vt1 (t.mem.read128 (s0.sp + off))).writeVReg128 vt2
        (t.mem.read128 (s0.sp + off + 16#64))).advancePC := by
    show (if !checkAddrSPAligned t _ then _ else _) = _
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal', Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [evalAddrMode, CpuState.readReg64, h.sp, h.mem, hc1, hc2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [e, h.mem]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, h.regs, vregs_write _ _ _ _ (vregs_write _ _ _ _ h.vregs)⟩

theorem exec_stpSP [VmMeta VmExt] (t : CpuState OsExt VmExt) (vt1 vt2 : BitVec 5) (off : BitVec 64)
    (hal : t.spAligned = true) (hw1 : t.mem.canWrite (t.sp + off) 16 = true)
    (hw2 : t.mem.canWrite (t.sp + off + 16#64) 16 = true) :
    execInstPure (.stpSimd .Q128 vt1 vt2 (.Offset .sp off)) t =
      (t.setMem ((t.mem.write128 (t.sp + off) (t.readVReg128 vt1)).write128 (t.sp + off + 16#64)
        (t.readVReg128 vt2))).advancePC := by
  show (if !checkAddrSPAligned t _ then _ else _) = _
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  simp only [evalAddrMode, CpuState.readReg64]
  have hw1' : t.mem.canWrite (t.sp + off) SimdMemSize.Q128.bytes = true := hw1
  have hw2' : t.mem.canWrite (t.sp + off + 16#64) SimdMemSize.Q128.bytes = true := hw2
  simp only [hw1', hw2', Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

end Rules

end FPLean.Spikes.Integration
