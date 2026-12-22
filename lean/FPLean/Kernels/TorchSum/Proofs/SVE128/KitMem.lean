import FPLean.Kernels.TorchSum.Proofs.SVE128.Kit

/-!
# Phase 2 kit: load and store rules (untrusted, proved)

* `write64`/`write32`: permissions kept, bytes outside unchanged, read-back; `FrameOnly` for 8-byte writes;
* `stp x`/`stp d`/`str x` to the frame and the frame push `stp x29, x30, [sp, #-0xb0]!`, each giving a
  new base state `s1` whose memory differs from the old one only in the stored frame bytes;
* `ldp x`/`ldr x`/`ldr s`/`str s` for the forms of the listing; scalar `fadd`; `dup s, v.s[i]`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-! ## 8- and 4-byte stores -/

theorem wB_point (m : Memory) (a0 : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hl : bs.length = n)
    (hn : n ≤ 2 ^ 64) (a : BitVec 64) :
    if _h : (a - a0).toNat < n then
      (m.writeBytes a0 bs).read8 a = bs.getD (a - a0).toNat 0#8 ∧
        (m.writeBytes a0 bs).isLazyFree a = false
    else (m.writeBytes a0 bs).cells a = m.cells a := by
  subst hl
  have := writeBytes_pointwise_core m a0 bs hn a
  split
  · rename_i h
    simp only [h, ↓reduceDIte] at this
    refine ⟨?_, this.2⟩
    rw [this.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    simp only [h, ↓reduceDIte] at this
    exact this

theorem w64_point (m : Memory) (a0 : BitVec 64) (v : BitVec 64) (a : BitVec 64) :
    if _h : (a - a0).toNat < 8 then
      (m.write64 a0 v).read8 a = (leBytes64 v).getD (a - a0).toNat 0#8 ∧
        (m.write64 a0 v).isLazyFree a = false
    else (m.write64 a0 v).cells a = m.cells a := by
  rw [write64_eq_writeBytes_core]; exact wB_point m a0 _ 8 rfl (by decide) a

theorem w32_point (m : Memory) (a0 : BitVec 64) (v : BitVec 32) (a : BitVec 64) :
    if _h : (a - a0).toNat < 4 then
      (m.write32 a0 v).read8 a = (leBytes32 v).getD (a - a0).toNat 0#8 ∧
        (m.write32 a0 v).isLazyFree a = false
    else (m.write32 a0 v).cells a = m.cells a := by
  rw [write32_eq_writeBytes_core]; exact wB_point m a0 _ 4 rfl (by decide) a

theorem w64_perm (m : Memory) (a0 v a : BitVec 64) : (m.write64 a0 v).perm a = m.perm a := by
  rw [write64_eq_writeBytes_core, perm_writeBytes_core]
theorem w32_perm (m : Memory) (a0 : BitVec 64) (v : BitVec 32) (a : BitVec 64) :
    (m.write32 a0 v).perm a = m.perm a := by
  rw [write32_eq_writeBytes_core, perm_writeBytes_core]

theorem w64_out {m : Memory} {a0 a : BitVec 64} (v : BitVec 64) (h : ¬ (a - a0).toNat < 8) :
    (m.write64 a0 v).cells a = m.cells a := by
  have := w64_point m a0 v a
  simp only [h, ↓reduceDIte] at this; exact this
theorem w32_out {m : Memory} {a0 a : BitVec 64} (v : BitVec 32) (h : ¬ (a - a0).toNat < 4) :
    (m.write32 a0 v).cells a = m.cells a := by
  have := w32_point m a0 v a
  simp only [h, ↓reduceDIte] at this; exact this

theorem leBytes64_read (v : BitVec 64) (b : Nat → BitVec 8)
    (hb : ∀ k, k < 8 → b k = (leBytes64 v).getD k 0#8) :
    (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0) = v := by
  simp only [hb _ (by decide : (0:Nat) < 8), hb _ (by decide : (1:Nat) < 8), hb _ (by decide : (2:Nat) < 8),
    hb _ (by decide : (3:Nat) < 8), hb _ (by decide : (4:Nat) < 8), hb _ (by decide : (5:Nat) < 8),
    hb _ (by decide : (6:Nat) < 8), hb _ (by decide : (7:Nat) < 8)]
  simp only [leBytes64, List.getD_cons_succ, List.getD_cons_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs
  all_goals simp (disch := omega) only [decide_eq_true, Bool.true_and, Nat.zero_add]
  all_goals (congr 1; omega)

theorem read64_bytes (m : Memory) (a0 : BitVec 64) : m.read64 a0 =
    (m.read8 (a0 + BitVec.ofNat 64 7) ++ m.read8 (a0 + BitVec.ofNat 64 6) ++
      m.read8 (a0 + BitVec.ofNat 64 5) ++ m.read8 (a0 + BitVec.ofNat 64 4) ++
      m.read8 (a0 + BitVec.ofNat 64 3) ++ m.read8 (a0 + BitVec.ofNat 64 2) ++
      m.read8 (a0 + BitVec.ofNat 64 1) ++ m.read8 (a0 + BitVec.ofNat 64 0)) := rfl

/-- A 64-bit read of eight known little-endian bytes. -/
theorem read64_of_bytes {m : Memory} {a v : BitVec 64}
    (h : ∀ k, k < 8 → m.read8 (a + BitVec.ofNat 64 k) = (leBytes64 v).getD k 0#8) : m.read64 a = v := by
  rw [read64_bytes]
  exact leBytes64_read v (fun k => m.read8 (a + BitVec.ofNat 64 k)) h

theorem w64_read64 (m : Memory) (a0 v : BitVec 64) : (m.write64 a0 v).read64 a0 = v := by
  apply read64_of_bytes
  intro k hk
  have hk' : (a0 + BitVec.ofNat 64 k - a0).toNat = k := by
    rw [sub_self_add, BitVec.toNat_ofNat]; omega
  have := w64_point m a0 v (a0 + BitVec.ofNat 64 k)
  simp only [hk', hk, ↓reduceDIte] at this
  exact this.1

/-! ## Stores to the frame -/

theorem near_frameN (E : Env) {a : BitVec 64} {j n : Nat} (hj : j + n ≤ 176)
    (h : (a - (E.spF + BitVec.ofNat 64 j)).toNat < n) : E.frame a := by
  show (a - E.spF).toNat < 176
  have hj' : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem frameOnly_w64 (E : Env) (m : Memory) (j : Nat) (hj : j + 8 ≤ 176) (v : BitVec 64) :
    FrameOnly E m (m.write64 (E.spF + BitVec.ofNat 64 j) v) where
  perm a := w64_perm _ _ _ _
  out a h := w64_out v fun h' => h (near_frameN E hj h')
  lazy a _ l := by
    have := w64_point m (E.spF + BitVec.ofNat 64 j) v a
    split at this
    · exact this.2
    · rw [Mem.isLazyFree, this]; exact l

/-- Bytes of the frame outside `[j, j + n)` (offsets from `spF`) agree. -/
def SameBut (E : Env) (j n : Nat) (m m' : Memory) : Prop :=
  ∀ a, ¬ (j ≤ (a - E.spF).toNat ∧ (a - E.spF).toNat < j + n) → m'.read8 a = m.read8 a

theorem sameBut_w64 (E : Env) (m : Memory) (j : Nat) (hj : j + 8 ≤ 176) (v : BitVec 64) :
    SameBut E j 8 m (m.write64 (E.spF + BitVec.ofNat 64 j) v) := by
  intro a ha
  refine read8_of_cells (w64_out v fun h => ha ?_)
  have hj' : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  constructor <;> bv_omega

/-- Reads of the frame outside the stored range are unchanged. -/
theorem SameBut.read64 {E : Env} {j n : Nat} {m m' : Memory} (h : SameBut E j n m m') (c : Nat)
    (hc : c + 8 ≤ 176) (hd : c + 8 ≤ j ∨ j + n ≤ c) :
    m'.read64 (E.spF + BitVec.ofNat 64 c) = m.read64 (E.spF + BitVec.ofNat 64 c) :=
  read64_congr fun k hk => h _ (by
    rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)

theorem SameBut.read128 {E : Env} {j n : Nat} {m m' : Memory} (h : SameBut E j n m m') (c : Nat)
    (hc : c + 16 ≤ 176) (hd : c + 16 ≤ j ∨ j + n ≤ c) :
    m'.read128 (E.spF + BitVec.ofNat 64 c) = m.read128 (E.spF + BitVec.ofNat 64 c) :=
  read128_congr fun k hk => h _ (by
    rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)

theorem frame_canWriteN {E : Env} {m : Memory} (hp : ∀ a, E.frame a → m.perm a = some Perm.rw)
    (j n : Nat) (hj : j + n ≤ 176) : m.canWrite (E.spF + BitVec.ofNat 64 j) n = true := by
  apply allPerm_of
  intro k hk
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, hp _ (frame_at E (j := j + k) (by omega))]
  rfl

/-- What a pair of 8-byte stores at frame offset `j` leaves: the new memory `m'`. -/
structure Stored (E : Env) (j : Nat) (v1 v2 : BitVec 64) (m m' : Memory) : Prop where
  fo : FrameOnly E m m'
  r1 : m'.read64 (E.spF + BitVec.ofNat 64 j) = v1
  r2 : m'.read64 (E.spF + BitVec.ofNat 64 (j + 8)) = v2
  same : SameBut E j 16 m m'

theorem stored_pair (E : Env) (m : Memory) (j : Nat) (hj : j + 16 ≤ 176) (v1 v2 : BitVec 64) :
    Stored E j v1 v2 m ((m.write64 (E.spF + BitVec.ofNat 64 j) v1).write64
      (E.spF + BitVec.ofNat 64 (j + 8)) v2) where
  fo := frameOnly_trans (frameOnly_w64 E _ j (by omega) _) (frameOnly_w64 E _ (j + 8) (by omega) _)
  r1 := by
    rw [(sameBut_w64 E _ (j + 8) (by omega) v2).read64 j (by omega) (by omega)]; exact w64_read64 _ _ _
  r2 := w64_read64 _ _ _
  same a ha := by
    rw [sameBut_w64 E _ (j + 8) (by omega) v2 a (by omega), sameBut_w64 E _ j (by omega) v1 a (by omega)]

section Rules

variable {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
  {fl : BitVec 32} {ps : PState}

theorem tr_mem (h : Tr s0 t pc gr vr fl ps) {i : Instr} {m : Memory}
    (e : execInstPure i t = (t.setMem m).advancePC) :
    Tr (s0.setMem m) (execInstPure i t) (pc + 4#64) gr vr fl ps := by
  rw [e]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), rfl, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩

theorem al_of (h : Tr s0 t pc gr vr fl ps) (hal : s0.spAligned = true) : t.spAligned = true := by
  unfold CpuState.spAligned at *; rw [h.sp]; exact hal

theorem e8 (E : Env) (j : Nat) : E.spF + BitVec.ofNat 64 j + 8#64 = E.spF + BitVec.ofNat 64 (j + 8) := by
  rw [BitVec.add_assoc, ofNat_add]

/-- `stp xa, xb, [sp, #j]` inside the frame. -/
theorem tr_stpX {E : Env} (h : Tr s0 t pc gr vr fl ps) (r1 r2 : BitVec 5) (j : Nat) (hj : j + 16 ≤ 176)
    (hsp : s0.sp = E.spF) (hal : s0.spAligned = true)
    (hp : ∀ a, E.frame a → s0.mem.perm a = some Perm.rw)
    (h1 : (r1 == 31#5) = false := by decide) (h2 : (r2 == 31#5) = false := by decide) :
    ∃ m1, Tr (s0.setMem m1)
      (execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp (BitVec.ofNat 64 j))) t)
      (pc + 4#64) gr vr fl ps ∧ Stored E j (gr r1) (gr r2) s0.mem m1 := by
  refine ⟨_, tr_mem h ?_, stored_pair E s0.mem j hj _ _⟩
  have hw1 := frame_canWriteN hp j 8 (by omega)
  have hw2 := frame_canWriteN hp (j + 8) 8 (by omega)
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, al_of h hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, show t.readReg64 .sp = E.spF from h.sp.trans hsp,
    h.mem, e8, show (MemWidth.X64).bytes = 8 from rfl, hw1, hw2, Bool.and_self, rd64 h r1 h1, rd64 h r2 h2]
  rfl

/-- `stp da, db, [sp, #j]` inside the frame. -/
theorem tr_stpD {E : Env} (h : Tr s0 t pc gr vr fl ps) (v1 v2 : BitVec 5) (j : Nat) (hj : j + 16 ≤ 176)
    (hsp : s0.sp = E.spF) (hal : s0.spAligned = true)
    (hp : ∀ a, E.frame a → s0.mem.perm a = some Perm.rw) :
    ∃ m1, Tr (s0.setMem m1) (execInstPure (.stpSimd .D64 v1 v2 (.Offset .sp (BitVec.ofNat 64 j))) t)
      (pc + 4#64) gr vr fl ps ∧ Stored E j ((vr v1).truncate 64) ((vr v2).truncate 64) s0.mem m1 := by
  refine ⟨_, tr_mem h ?_, stored_pair E s0.mem j hj _ _⟩
  have hw1 := frame_canWriteN hp j 8 (by omega)
  have hw2 := frame_canWriteN hp (j + 8) 8 (by omega)
  show (if !checkAddrSPAligned t _ then _ else _) = _
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, al_of h hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, show t.readReg64 .sp = E.spF from h.sp.trans hsp,
    h.mem, e8, show (SimdMemSize.D64).bytes = 8 from rfl, hw1, hw2, Bool.and_self,
    show t.readVReg128 v1 = vr v1 from h.vregs v1, show t.readVReg128 v2 = vr v2 from h.vregs v2]
  rfl

/-- `str xa, [sp, #j]` inside the frame. -/
theorem tr_strX {E : Env} (h : Tr s0 t pc gr vr fl ps) (r1 : BitVec 5) (j : Nat) (hj : j + 8 ≤ 176)
    (hsp : s0.sp = E.spF) (hal : s0.spAligned = true)
    (hp : ∀ a, E.frame a → s0.mem.perm a = some Perm.rw) (h1 : (r1 == 31#5) = false := by decide) :
    ∃ m1, Tr (s0.setMem m1) (execInstPure (.str .X64 (.gpr r1) (.Offset .sp (BitVec.ofNat 64 j))) t)
      (pc + 4#64) gr vr fl ps ∧ FrameOnly E s0.mem m1 ∧ m1.read64 (E.spF + BitVec.ofNat 64 j) = gr r1 ∧
      SameBut E j 8 s0.mem m1 := by
  refine ⟨_, tr_mem h ?_, frameOnly_w64 E s0.mem j hj (gr r1), w64_read64 _ _ _, sameBut_w64 E _ j hj _⟩
  have hw1 := frame_canWriteN hp j 8 (by omega)
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, al_of h hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, show t.readReg64 .sp = E.spF from h.sp.trans hsp,
    h.mem, show (MemWidth.X64).bytes = 8 from rfl, hw1, rd64 h r1 h1]
  rfl

/-- `stp xa, xb, [sp, #-0xb0]!`: the frame push. The new base state has the new memory and `sp = spF`. -/
theorem tr_push {E : Env} (h : Tr s0 t pc gr vr fl ps) (r1 r2 : BitVec 5) (off : BitVec 64)
    (hsp : s0.sp + off = E.spF) (hal : s0.spAligned = true)
    (hp : ∀ a, E.frame a → s0.mem.perm a = some Perm.rw)
    (h1 : (r1 == 31#5) = false := by decide) (h2 : (r2 == 31#5) = false := by decide) :
    ∃ m1, Tr (withSp (s0.setMem m1) E.spF)
      (execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.PreIndex .sp off)) t)
      (pc + 4#64) gr vr fl ps ∧ Stored E 0 (gr r1) (gr r2) s0.mem m1 := by
  refine ⟨_, ?_, stored_pair E s0.mem 0 (by decide) _ _⟩
  have hw1 := frame_canWriteN hp 0 8 (by omega)
  have hw2 := frame_canWriteN hp (0 + 8) 8 (by omega)
  have e0 : t.sp + off = E.spF + BitVec.ofNat 64 0 := by rw [h.sp, hsp]; simp
  have e : execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.PreIndex .sp off)) t =
      ((t.setMem ((s0.mem.write64 (E.spF + BitVec.ofNat 64 0) (gr r1)).write64
        (E.spF + BitVec.ofNat 64 (0 + 8)) (gr r2))).writeReg64 .sp (E.spF + BitVec.ofNat 64 0)).advancePC := by
    simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, al_of h hal,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, show t.readReg64 .sp = t.sp from rfl, e0,
      h.mem, e8, show (MemWidth.X64).bytes = 8 from rfl, hw1, hw2, Bool.and_self, rd64 h r1 h1, rd64 h r2 h2]
    rfl
  rw [e]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), rfl, h.os, h.tp, h.ex, h.dit,
    (by show E.spF + BitVec.ofNat 64 0 = E.spF; simp), h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩

/-! ## Loads through a general register or `sp` -/

/-- `ldp xa, xb, [xn, #off]`. -/
theorem tr_ldpXg (h : Tr s0 t pc gr vr fl ps) (r1 r2 n : BitVec 5) (off : BitVec 64)
    (hc1 : s0.mem.canRead (gr n + off) 8 = true) (hc2 : s0.mem.canRead (gr n + off + 8#64) 8 = true)
    (h1 : (r1 == 31#5) = false := by decide) (h2 : (r2 == 31#5) = false := by decide)
    (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.ldp .W64 false (.gpr r1) (.gpr r2) (.Offset (.gpr n) off)) t) (pc + 4#64)
      (upd (upd gr r1 (s0.mem.read64 (gr n + off))) r2 (s0.mem.read64 (gr n + off + 8#64))) vr fl ps := by
  have e : execInstPure (.ldp .W64 false (.gpr r1) (.gpr r2) (.Offset (.gpr n) off)) t =
      ((t.writeReg64 (.gpr r1) (s0.mem.read64 (gr n + off))).writeReg64 (.gpr r2)
        (s0.mem.read64 (gr n + off + 8#64))).advancePC := by
    simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, rd64 h n hn, h.mem,
      show (MemWidth.X64).bytes = 8 from rfl, hc1, hc2, Bool.and_self]
    rfl
  rw [e]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, regs_write _ _ _ h2 _ (regs_write _ _ _ h1 _ h.regs), h.vregs⟩

/-- `ldr xa, [sp, #off]`. -/
theorem tr_ldrX (h : Tr s0 t pc gr vr fl ps) (r1 : BitVec 5) (off : BitVec 64) (hal : s0.spAligned = true)
    (hc : s0.mem.canRead (s0.sp + off) 8 = true) (h1 : (r1 == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.ldr .W64 .X64 false (.gpr r1) (.Offset .sp off)) t) (pc + 4#64)
      (upd gr r1 (s0.mem.read64 (s0.sp + off))) vr fl ps := by
  refine tr_gp h h1 ?_
  simp only [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, al_of h hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, show t.readReg64 .sp = s0.sp from h.sp,
    h.mem, show (MemWidth.X64).bytes = 8 from rfl, hc]
  rfl

/-- `ldr sd, [xn]`. -/
theorem tr_ldrS (h : Tr s0 t pc gr vr fl ps) (d n : BitVec 5)
    (hc : s0.mem.canRead (gr n) 4 = true) (hn : (n == 31#5) = false := by decide) :
    Tr s0 (execInstPure (.ldrSimd .S32 d (.Offset (.gpr n) 0#64)) t) (pc + 4#64) gr
      (upd vr d ((s0.mem.read32 (gr n)).zeroExtend 128)) fl ps := by
  refine tr_vr h ?_
  show (if !checkAddrSPAligned t _ then _ else _) = _
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, evalAddrMode, rd64 h n hn, BitVec.add_zero, h.mem,
    show (SimdMemSize.S32).bytes = 4 from rfl, hc]
  rfl

/-- `str sd, [xn]`: the new base state has the stored word. -/
theorem tr_strS (h : Tr s0 t pc gr vr fl ps) (d n : BitVec 5)
    (hc : s0.mem.canWrite (gr n) 4 = true) (hn : (n == 31#5) = false := by decide) :
    Tr (s0.setMem (s0.mem.write32 (gr n) ((vr d).truncate 32)))
      (execInstPure (.strSimd .S32 d (.Offset (.gpr n) 0#64)) t) (pc + 4#64) gr vr fl ps := by
  refine tr_mem h ?_
  show (if !checkAddrSPAligned t _ then _ else _) = _
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, evalAddrMode, rd64 h n hn, BitVec.add_zero, h.mem,
    show (SimdMemSize.S32).bytes = 4 from rfl, hc, show t.readVReg128 d = vr d from h.vregs d]
  rfl

/-! ## Scalar floating point -/

/-- `fadd sd, sn, sm`: value `add32`, flags `(fpAdd …).2`. -/
theorem tr_faddS (h : Tr s0 t pc gr vr fl ps) (m n d : BitVec 5) :
    Tr s0 (execInstPure (.fpDataProc2 0#2 m 2#4 n d) t) (pc + 4#64) gr
      (upd vr d ((add32 ((vr n).truncate 32) ((vr m).truncate 32)).zeroExtend 128))
      (fl ||| (fpAdd fpFormat32 .RNE ((vr n).truncate 32) ((vr m).truncate 32)).2) ps := by
  have e : execInstPure (.fpDataProc2 0#2 m 2#4 n d) t =
      ((t.writeVReg128 d ((add32 (t.readVReg32 n) (t.readVReg32 m)).zeroExtend 128)).orFpsr
        (fpAdd fpFormat32 .RNE (t.readVReg32 n) (t.readVReg32 m)).2).advancePC := rfl
  have hn : t.readVReg32 n = (vr n).truncate 32 := congrArg (BitVec.truncate 32) (h.vregs n)
  have hm : t.readVReg32 m = (vr m).truncate 32 := congrArg (BitVec.truncate 32) (h.vregs m)
  rw [e, hn, hm]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), h.mem, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, (by show t.fpsr ||| _ = _; rw [h.fpsr, BitVec.or_assoc]), h.pst, h.regs, vregs_write _ _ _ _ h.vregs⟩

/-- `mov sd, vn.s[i]` (`dup sd, vn.s[i]`), `i = 1, 2, 3`: `imm5 = 8 i + 4`. -/
theorem tr_dupS (h : Tr s0 t pc gr vr fl ps) (n d : BitVec 5) (i : Nat) (hi : i < 4) :
    Tr s0 (execInstPure (.simdDupScalar (BitVec.ofNat 5 (8 * i + 4)) n d) t) (pc + 4#64) gr
      (upd vr d ((lane32 (vr n) i).zeroExtend 128)) fl ps := by
  refine tr_vr h ?_
  have e : ∀ x : BitVec 128, evalSimdDupScalar (BitVec.ofNat 5 (8 * i + 4)) x = (lane32 x i).zeroExtend 128 := by
    intro x
    interval_cases i <;>
    · simp [evalSimdDupScalar, getSimdLane, lane32]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_extractLsb']
      rw [show (4294967295#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      by_cases h32 : k < 32 <;> simp [h32, hk, Bool.and_comm]
  have hne : ((BitVec.ofNat 5 (8 * i + 4)).extractLsb' 0 4 == 0#4) = false := by interval_cases i <;> rfl
  show (if _ then _ else _) = _
  rw [hne, e]
  simp only [Bool.false_eq_true, ↓reduceIte, show t.readVReg128 n = vr n from h.vregs n]

end Rules

/-! ## The prologue's index values -/

/-- `q = 8 m + d` with `d < 8`, `nT = d / 2`. -/
theorem q_split (E : Env) : ∃ d, d < 8 ∧ E.q = 8 * E.m + d ∧ E.nT = d / 2 := by
  have h1 : 8 * E.m ≤ E.q := by unfold Env.m Env.q; omega
  have h2 : E.q < 8 * E.m + 8 := by unfold Env.m Env.q; omega
  exact ⟨E.q - 8 * E.m, by omega, by omega, rfl⟩

theorem x5v_eq (E : Env) {d : Nat} (hq : E.q = 8 * E.m + d) : E.x5₀ = BitVec.ofNat 64 d - 2#64 := by
  unfold Env.x5₀
  rw [hq, ← ofNat_add]
  bv_omega

/-- `x12 = iv` (also for `nT = 0`, by wrap-around). -/
theorem x12v_eq (E : Env) : E.x12v = BitVec.ofNat 64 E.iv := by
  obtain ⟨d, hd, hq, hn⟩ := q_split E
  have key : (BitVec.ofNat 64 d - 2#64) &&& ~~~1#64 = BitVec.ofNat 64 (2 * (d / 2)) - 2#64 := by
    interval_cases d <;> rfl
  unfold Env.x12v Env.iv
  rw [x5v_eq E hq, key, hn, ← ofNat_add, ← ofNat_add]
  bv_omega

/-- `x13 = 128 m + 32 nT` when there is a vector-tail step. -/
theorem x13v_eq (E : Env) (h : 0 < E.nT) : E.x13v = BitVec.ofNat 64 (128 * E.m + 32 * E.nT) := by
  obtain ⟨d, hd, hq, hn⟩ := q_split E
  have h2 : 2 ≤ d := by omega
  have key : (BitVec.ofNat 64 d - 2#64) >>> 1 = BitVec.ofNat 64 (d / 2 - 1) := by
    interval_cases d <;> rfl
  unfold Env.x13v
  rw [x5v_eq E hq, key, hn, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add, ofNat_add, shlN]
  congr 1; omega

/-! ## Exits -/

/-- `Mid` across a `Tr` over the entry state itself (no store): the control registers unchanged. -/
theorem mid_of_tr {E : Env} {b : Bool} {f fl : BitVec 32} {s t : State} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {ps : PState} (hm : Mid E b f s)
    (h : Tr s t pc gr vr fl ps) (hg : ∀ i ∈ ctlRegs, gr i = s.regs.read i)
    (h21 : b = false → gr 21#5 = s.regs.read 21#5) : Mid E b (f ||| fl) t :=
  ⟨h.run, h.sp.trans hm.sp, h.vl.trans hm.vl, by rw [h.fpsr, hm.fpsr, BitVec.or_assoc],
    ctl_congr hm.ctl fun i hi => (h.regs i).trans (hg i hi), slots_congr h.mem hm.slots,
    fun hb => ((h.regs _).trans (h21 hb)).trans (hm.x21 hb)⟩

/-! ## Pointers and the output word -/

section Out

variable {code : List (BitVec 8)} {E : Env} {m : Memory}

theorem canRead_of {m : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ k, k < n → (m.perm (a + BitVec.ofNat 64 k)).r = true ∧ m.metaReadable (a + BitVec.ofNat 64 k) = true) :
    m.canRead a n = true := by
  simp only [Mem.canRead, Bool.and_eq_true]
  exact ⟨allPerm_of _ _ fun k hk => (h k hk).1, allMeta_of _ _ fun k hk => (h k hk).2⟩

theorem ptr_canRead (hm : MemOK code E m) (j : Nat) (hj : j + 8 ≤ 16) :
    m.canRead (E.dataP + BitVec.ofNat 64 j) 8 = true := canRead_of fun k hk => by
  rw [BitVec.add_assoc, ofNat_add]; exact ⟨(hm.ptr _ (by omega)).1, (hm.ptr _ (by omega)).2.1⟩

theorem ptr_out (hm : MemOK code E m) : m.read64 E.dataP = E.outP := read64_of_bytes fun k hk => by
  rw [(hm.ptr k (by omega)).2.2]; interval_cases k <;> rfl
theorem ptr_in (hm : MemOK code E m) : m.read64 (E.dataP + 8#64) = E.inP := read64_of_bytes fun k hk => by
  rw [show E.dataP + 8#64 + BitVec.ofNat 64 k = E.dataP + BitVec.ofNat 64 (8 + k) by
    rw [BitVec.add_assoc, ← ofNat_add], (hm.ptr _ (by omega)).2.2]
  interval_cases k <;> rfl

theorem out_canRead (hm : MemOK code E m) : m.canRead E.outP 4 = true := canRead_of fun k hk => by
  rw [(hm.outRW k hk).1]; exact ⟨rfl, (hm.outRW k hk).2⟩
theorem out_canWrite (hm : MemOK code E m) : m.canWrite E.outP 4 = true := allPerm_of _ _ fun k hk => by
  rw [(hm.outRW k hk).1]; rfl

theorem outIs_w32 (v : BitVec 32) : OutIs E (m.write32 E.outP v) v := fun k hk => by
  have hk' : (E.outP + BitVec.ofNat 64 k - E.outP).toNat = k := by
    rw [sub_self_add, BitVec.toNat_ofNat]; omega
  have := w32_point m E.outP v (E.outP + BitVec.ofNat 64 k)
  simp only [hk', hk, ↓reduceDIte] at this
  exact this.1

/-- `Keep … true` across the store of the result word (registers `x22..x28` unchanged). -/
theorem keep_out {s t : State} (hm : MemOK code E s.mem) (v : BitVec 32)
    (ht : t.mem = s.mem.write32 E.outP v)
    (hr : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → t.regs.read i = s.regs.read i) :
    Keep E true s t := by
  have hz : ∀ a, t.mem.isLazyFree a = s.mem.isLazyFree a := fun a => by
    rw [ht]
    have := w32_point s.mem E.outP v a
    split at this
    · rename_i h
      have h2 := (hm.outRW _ h).2
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, FPLean.Spikes.Integration.metaReadable_eq] at h2
      rw [this.2]; simpa using h2.symm
    · rw [Mem.isLazyFree, this]; rfl
  refine ⟨fun a => by rw [ht]; exact w32_perm _ _ _ _, fun a => by rw [FPLean.Spikes.Integration.metaReadable_eq, FPLean.Spikes.Integration.metaReadable_eq, hz], hz,
    fun a _ ho => ?_, hr⟩
  rw [ht]
  refine read8_of_cells (w32_out v fun h => ?_)
  rcases ho with ho | ho
  · cases ho
  · exact ho h

end Out

end FPLean.Kernels.SVE128
