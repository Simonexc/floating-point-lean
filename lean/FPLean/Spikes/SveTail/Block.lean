import FPLean.Spikes.SveTail.Lanes
import FPLean.Spikes.SveTail.VlPreserve
import FPLean.Trusted.Proofs.ISAExtDecode

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 FPLean.Trusted

variable {OsExt VmExt : Type}

def iWL0 : Instr := .sve (.whileCmp .S32 .lo true 31#5 5#5 0#4)
def iLD : Instr := .sve (.ld1Reg .normal .S32 .S32 false 0#3 6#5 0#5 3#5)
def iADD : Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 4#12 false
def iWL1 : Instr := .sve (.whileCmp .S32 .lo true 0#5 5#5 0#4)
def iBNE : Instr := .bCond .NE 0xfffffffffffffff0#64

theorem dec0 : decode 0x25a51fe0#32 = some iWL0 := rfl
theorem dec1 : decode 0xd503201f#32 = some .nop := rfl
theorem dec2 : decode 0xa54040c3#32 = some iLD := rfl
theorem dec3 : decode 0x91001000#32 = some iADD := rfl
theorem dec5 : decode 0x25a51c00#32 = some iWL1 := rfl
theorem dec6 : decode 0x54ffff81#32 = some iBNE := rfl
theorem decx4 : decodeExt 0x65982062#32 = some (.faddaS 0#3 3#5 2#5) := by decide
theorem decx0 : decodeExt 0x25a51fe0#32 = none := by decide
theorem decx1 : decodeExt 0xd503201f#32 = none := by decide
theorem decx2 : decodeExt 0xa54040c3#32 = none := by decide
theorem decx3 : decodeExt 0x91001000#32 = none := by decide
theorem decx5 : decodeExt 0x25a51c00#32 = none := by decide
theorem decx6 : decodeExt 0x54ffff81#32 = none := by decide

theorem exec_wl [VmMeta VmExt] (rn : BitVec 5) (t : CpuState OsExt VmExt) :
    execInstPure (.sve (.whileCmp .S32 .lo true rn 5#5 0#4)) t =
      ((t.setPState (Sve.predTestPState t.sve.pMask
          (Sve.evalWhileBits .S32 .lo (t.readReg64 (Reg.fromZRBits rn)) (t.readReg64 (Reg.fromZRBits 5#5))
            (SveElemSize.S32.lanes t.sve.vlBytes))
          (SveElemSize.S32.lanes t.sve.vlBytes) SveElemSize.S32.bytes)).writePReg 0#4
        (Sve.evalWhileBits .S32 .lo (t.readReg64 (Reg.fromZRBits rn)) (t.readReg64 (Reg.fromZRBits 5#5))
            (SveElemSize.S32.lanes t.sve.vlBytes))).advancePC := rfl

theorem exec_ld [VmMeta VmExt] (t : CpuState OsExt VmExt) :
    execInstPure iLD t = Sve.execLd1Normal .S32 .S32 false 0#3 3#5
      (t.readReg64 (Reg.fromSPBits 6#5) + (t.readReg64 (Reg.fromZRBits 0#5) <<< 2)) t := rfl

theorem exec_add [VmMeta VmExt] (t : CpuState OsExt VmExt) :
    execInstPure iADD t =
      (t.writeReg64 (.gpr 0#5) (AddWithCarry64 (t.readReg64 (.gpr 0#5)) 4#64 false).1).advancePC := rfl

theorem exec_bne [VmMeta VmExt] (t : CpuState OsExt VmExt) :
    execInstPure iBNE t = if ConditionHolds .NE t.pstate then t.setPC (t.pc + 0xfffffffffffffff0#64)
      else t.advancePC := rfl


/-! ## Invariant on the full state -/

/-- `t` is `s0` except for `pc`, the general registers `gr`, the SIMD registers `vr`, `P0 = P`,
    `FPSR = FPSR₀ ||| fl`, `NZCV = ps` (and the SVE state other than `VL`, `P0`). -/
structure Tr (s0 t : CpuState OsExt VmExt) (pc : BitVec 64) (gr : BitVec 5 → BitVec 64)
    (vr : BitVec 5 → BitVec 128) (P : BitVec 256) (fl : BitVec 32) (ps : PState) : Prop where
  run : t.status = .Running
  pc : t.pc = pc
  mem : t.mem = s0.mem
  os : t.os = s0.os
  tp : t.tpidrEl0 = s0.tpidrEl0
  ex : t.exclFails = s0.exclFails
  dit : t.dit = s0.dit
  sp : t.sp = s0.sp
  vl : t.sve.vlLen = 0#4
  p0 : t.readPReg 0#4 = P
  fpsr : t.fpsr = s0.fpsr ||| fl
  pst : t.pstate = ps
  regs : ∀ i, t.regs.read i = gr i
  vregs : ∀ i, t.vregs.read i = vr i

/-- Function update, as `RegFile.write`/`VRegFile.write`. -/
def upd {α : Type} (f : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else f j

/-- `P` mask for `VL = 128` (`PL = 16` bits). -/
def M0 : BitVec 256 := BitVec.allOnes 256 >>> (256 - 16)

def wlR (x y : BitVec 64) : BitVec 256 := Sve.evalWhileBits .S32 .lo x y 4
def wlP (x y : BitVec 64) : BitVec 256 := (wlR x y &&& M0) &&& M0
def wlPs (x y : BitVec 64) : PState := Sve.predTestPState M0 (wlR x y) 4 4

theorem pMask_vl0 (sv : SveState) (h : sv.vlLen = 0#4) : sv.pMask = M0 := by
  simp [SveState.pMask, SveState.plBits, SveState.vlQuads, h, M0]

theorem lanes_vl0 (sv : SveState) (h : sv.vlLen = 0#4) : SveElemSize.S32.lanes sv.vlBytes = 4 := by
  simp [SveElemSize.lanes, SveState.vlBytes, SveState.vlQuads, h, SveElemSize.bytes]

theorem pcAt_succ (base : BitVec 64) (k : Nat) : pcAt base k + 4#64 = pcAt base (k + 1) :=
  addr_succ base k

theorem readPReg_writePReg_self (t : CpuState OsExt VmExt) (v : BitVec 256)
    (h : t.sve.vlLen = 0#4) : (t.writePReg 0#4 v).readPReg 0#4 = (v &&& M0) &&& M0 := by
  simp [CpuState.readPReg, CpuState.writePReg, SveState.readPReg, SveState.writePReg, PRegFile.read,
    PRegFile.write, SveState.pMask, SveState.plBits, SveState.vlQuads, h, M0]

theorem tr_wl [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32} {ps : PState} (rn : BitVec 5)
    (h : Tr s0 t pc gr vr P fl ps) (x : BitVec 64) (hx : t.readReg64 (Reg.fromZRBits rn) = x) :
    Tr s0 (execInstPure (.sve (.whileCmp .S32 .lo true rn 5#5 0#4)) t) (pc + 4#64) gr vr
      (wlP x (gr 5#5)) fl (wlPs x (gr 5#5)) := by
  have hy : t.readReg64 (Reg.fromZRBits 5#5) = gr 5#5 := h.regs 5#5
  rw [exec_wl, hx, hy, lanes_vl0 _ h.vl, pMask_vl0 _ h.vl]
  have hb : SveElemSize.bytes SveElemSize.S32 = 4 := rfl
  rw [hb]
  exact {
    run := h.run, mem := h.mem, os := h.os, tp := h.tp, ex := h.ex, dit := h.dit, sp := h.sp,
    vl := h.vl, regs := h.regs, vregs := h.vregs, fpsr := h.fpsr, pst := rfl
    pc := by show t.pc + 4#64 = pc + 4#64; rw [h.pc]
    p0 := readPReg_writePReg_self (t.setPState _) _ h.vl }


/-- `P` with the first `k` `.S` lanes active (bits `0, 4, 8, 12`). -/
def pK : Nat → BitVec 256
  | 0 => 0#256
  | 1 => 0x1#256
  | 2 => 0x11#256
  | 3 => 0x111#256
  | _ => 0x1111#256

theorem wlP_0 : ∀ n, n < 9 → wlP 0#64 (BitVec.ofNat 64 n) = pK (min 4 n) := by decide
theorem wlP_4 : ∀ n, n < 9 → wlP 4#64 (BitVec.ofNat 64 n) = pK (n - 4) := by decide
theorem wlP_8 : ∀ n, n < 9 → wlP 8#64 (BitVec.ofNat 64 n) = pK 0 := by decide
theorem wlPs_0 : ∀ n, n < 9 → ConditionHolds .NE (wlPs 0#64 (BitVec.ofNat 64 n)) = decide (0 < n) := by
  decide
theorem wlPs_4 : ∀ n, n < 9 → ConditionHolds .NE (wlPs 4#64 (BitVec.ofNat 64 n)) = decide (4 < n) := by
  decide
theorem active_pK : ∀ k, k ≤ 4 → ∀ e, e < 4 → Sve.activePredElem (pK k) e 4 = decide (e < k) := by
  decide


/-! ## Steps -/

/-- One `StepExt` step on an unclaimed word: AlphaProof's deterministic `execInstPure`. -/
theorem reach_base [VmMeta VmExt] {prog : CpuProgram OsExt VmExt} {Q : CpuState OsExt VmExt → Prop}
    {t : CpuState OsExt VmExt} {w : BitVec 32} {inst : Instr}
    (hrun : t.status = .Running) (hf : fetchWord t.mem t.pc = some w) (hd : decode w = some inst)
    (hx : decodeExt w = none) (hns : inst ≠ .system false 0#16)
    (hk : StepReachesExt prog Q (execInstPure inst t)) : StepReachesExt prog Q t := by
  have hno : NoExtAt t := fun w' hw' => by rw [hf] at hw'; cases hw'; exact hx
  have hfm : prog.fetchMem t.mem t.pc = some inst := by rw [fetchMem_eq_bind, hf]; exact hd
  refine StepReachesExt.step hrun ⟨_, StepExt.base hno (Step.exec hrun hfm hns)⟩ ?_
  intro s' hs'
  have h := (stepExt_iff_step hno).1 hs'
  cases h with
  | exec _ hf' _ => rw [hfm] at hf'; cases hf'; exact hk
  | exec_svc _ hf' _ => rw [hfm] at hf'; cases hf'; exact absurd rfl hns
  | halt_unmapped _ hf' => rw [hfm] at hf'; cases hf'

theorem fetch_of_tr {s0 t : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32} {ps : PState} {k : Nat}
    (h : Tr s0 t (pcAt base k) gr vr P fl ps) (hc : TailCode s0.mem base) (hk : k < 7) :
    fetchWord t.mem t.pc = some (tailWords[k]'(by simp [tailWords]; omega)) := by
  rw [h.mem, h.pc]; exact hc k hk

theorem tr_nop [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr P fl ps) : Tr s0 (execInstPure .nop t) (pc + 4#64) gr vr P fl ps :=
  { run := h.run, mem := h.mem, os := h.os, tp := h.tp, ex := h.ex, dit := h.dit, sp := h.sp,
    vl := h.vl, regs := h.regs, vregs := h.vregs, fpsr := h.fpsr, pst := h.pst, p0 := h.p0
    pc := by show t.pc + 4#64 = pc + 4#64; rw [h.pc] }

theorem tr_add [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr P fl ps) :
    Tr s0 (execInstPure iADD t) (pc + 4#64) (upd gr 0#5 (AddWithCarry64 (gr 0#5) 4#64 false).1) vr P fl
      ps := by
  rw [exec_add]
  have hx : t.readReg64 (.gpr 0#5) = gr 0#5 := h.regs 0#5
  rw [hx]
  refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.p0, h.fpsr, h.pst, ?_, h.vregs⟩
  · show t.pc + 4#64 = pc + 4#64; rw [h.pc]
  · intro i
    show (if i = 0#5 then _ else t.regs.read i) = _
    unfold upd; split <;> simp_all [h.regs]

theorem tr_bcond [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32}
    {ps : PState} (off : BitVec 64) (h : Tr s0 t pc gr vr P fl ps) :
    Tr s0 (execInstPure (.bCond .NE off) t)
      (if ConditionHolds .NE ps then pc + off else pc + 4#64) gr vr P fl ps := by
  show Tr s0 (if ConditionHolds .NE t.pstate then t.setPC (t.pc + off) else t.advancePC) _ gr vr P fl ps
  rw [h.pst]
  split
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.p0, h.fpsr, h.pst, h.regs,
      h.vregs⟩
    show t.pc + _ = _; rw [h.pc]
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.p0, h.fpsr, h.pst, h.regs,
      h.vregs⟩
    show t.pc + 4#64 = _; rw [h.pc]

theorem addr_add (p : BitVec 64) (a e : Nat) :
    p + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * e) = p + BitVec.ofNat 64 (4 * (a + e)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

theorem zeroExtend_pg0 : BitVec.zeroExtend 4 (0#3) = 0#4 := rfl

theorem tr_ld [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32}
    {ps : PState} (h : Tr s0 t pc gr vr P fl ps) (a k : Nat) (p : BitVec 64) (hk : k ≤ 4)
    (hP : P = pK k) (ha : gr 0#5 <<< 2 = BitVec.ofNat 64 (4 * a)) (hp : gr 6#5 = p)
    (hcan : ∀ e, e < k → s0.mem.canRead (p + BitVec.ofNat 64 (4 * (a + e))) 4 = true) :
    ∃ v3 : BitVec 128, Tr s0 (execInstPure iLD t) (pc + 4#64) gr (upd vr 3#5 v3) P fl ps ∧
      ∀ e, e < 4 → Sve.getZElem ((execInstPure iLD t).readZReg 3#5) e 32 =
        if e < k then s0.mem.read32 (p + BitVec.ofNat 64 (4 * (a + e))) else 0#32 := by
  have h6 : t.readReg64 (Reg.fromSPBits 6#5) = p := (h.regs 6#5).trans hp
  have h0 : t.readReg64 (Reg.fromZRBits 0#5) <<< 2 = BitVec.ofNat 64 (4 * a) := by
    rw [← ha]; show t.regs.read 0#5 <<< 2 = _; rw [h.regs 0#5]
  rw [exec_ld, h6, h0]
  have hcan' : ∀ e', 0 ≤ e' → e' < 0 + 4 → Sve.activePredElem (pK k) e' 4 = true →
      t.mem.canRead (p + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * e')) 4 = true := by
    intro e' _ h2 h3
    rw [active_pK k hk e' (by omega)] at h3
    rw [addr_add, h.mem]
    exact hcan e' (by simpa using h3)
  obtain ⟨acc', hgo, hget⟩ := ld1w_go t (pK k) (p + BitVec.ofNat 64 (4 * a)) 4 0 0#2048 (by omega)
    hcan'
  have hA : p + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * 0) = p + BitVec.ofNat 64 (4 * a) := by
    simp
  rw [hA] at hgo
  have hst : Sve.execLd1Normal .S32 .S32 false 0#3 3#5 (p + BitVec.ofNat 64 (4 * a)) t =
      (t.writeZReg 3#5 acc').advancePC := by
    unfold Sve.execLd1Normal
    simp only [lanes_vl0 _ h.vl, zeroExtend_pg0, h.p0, hP]
    have hb : SveElemSize.bytes SveElemSize.S32 = 4 := rfl
    simp only [hb, hgo]
  rw [hst]
  refine ⟨(acc' &&& t.sve.zMask).truncate 128, ?_, ?_⟩
  · refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.p0, h.fpsr, h.pst, h.regs, ?_⟩
    · show t.pc + 4#64 = pc + 4#64; rw [h.pc]
    · intro i
      show (if i = 3#5 then _ else t.vregs.regs i) = _
      unfold upd; split
      · rfl
      · exact h.vregs i
  · intro e he
    have := getZElem_readZReg_writeZReg t 3#5 acc' h.vl e he
    refine this.trans ?_
    rw [hget e (by omega), active_pK k hk e he, addr_add, h.mem]
    by_cases hek : e < k
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega, by simpa using hek⟩, ite_eq_left hek]
    · rw [ite_eq_right (fun hh => hek (by simpa using hh.2.2)), ite_eq_right hek, getZElem_zero]

theorem filter_pK : ∀ k, k ≤ 4 →
    (List.range' 0 4).filter (fun e => Sve.activePredElem (pK k) e 4) = List.range' 0 k := by
  decide

theorem fold_range' (z : BitVec 2048) (ys : List (BitVec 32)) (j : Nat)
    (hz : ∀ i (hi : i < ys.length), Sve.getZElem z (j + i) 32 = ys[i]) (init : BitVec 32 × BitVec 32) :
    (List.range' j ys.length).foldl (faddaStep z) init = ys.foldl addStep init := by
  induction ys generalizing j init with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.range'_succ, List.foldl_cons]
    have h0 := hz 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have : faddaStep z init j = addStep init y := by
      simp only [faddaStep, addStep, h0]
    rw [this]
    exact ih (j + 1) (fun i hi => by
      have := hz (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) _

theorem tr_fadda [VmMeta VmExt] {s0 t : CpuState OsExt VmExt} {pc : BitVec 64}
    {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32}
    {ps : PState} (h : Tr s0 t pc gr vr P fl ps) (k : Nat) (hk : k ≤ 4) (hP : P = pK k)
    (ys : List (BitVec 32)) (hys : ys.length = k)
    (hz : ∀ i (hi : i < ys.length), Sve.getZElem (t.readZReg 3#5) (0 + i) 32 = ys[i]) :
    Tr s0 (execExt (.faddaS 0#3 3#5 2#5) t) (pc + 4#64) gr
      (upd vr 2#5 ((ys.foldl addStep ((vr 2#5).truncate 32, 0#32)).1.zeroExtend 128)) P
      (fl ||| (ys.foldl addStep ((vr 2#5).truncate 32, 0#32)).2) ps := by
  show Tr s0 (execFaddaS 0#3 3#5 2#5 t) _ _ _ _ _ _
  have hr : faddaLoop (t.readPReg (BitVec.zeroExtend 4 0#3)) (t.readZReg 3#5)
      (SveElemSize.S32.lanes t.sve.vlBytes) 0 (t.readVReg32 2#5) 0#32 =
      ys.foldl addStep ((vr 2#5).truncate 32, 0#32) := by
    rw [faddaLoop_eq_foldl, lanes_vl0 _ h.vl, zeroExtend_pg0, h.p0, hP, filter_pK k hk, ← hys,
      fold_range' _ ys 0 hz]
    have : t.readVReg32 2#5 = (vr 2#5).truncate 32 := congrArg (BitVec.truncate 32) (h.vregs 2#5)
    rw [this]
  unfold execFaddaS
  simp only
  rw [hr]
  refine ⟨h.run, ?_, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.p0, ?_, h.pst, h.regs, ?_⟩
  · show t.pc + 4#64 = pc + 4#64; rw [h.pc]
  · show t.fpsr ||| _ = _; rw [h.fpsr, BitVec.or_assoc]
  · intro i
    show (if i = 2#5 then _ else t.vregs.regs i) = _
    unfold upd; split
    · rfl
    · exact h.vregs i

theorem Tr.pc_eq {s0 t : CpuState OsExt VmExt} {pc pc' : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32} {ps : PState}
    (h : Tr s0 t pc gr vr P fl ps) (e : pc = pc') : Tr s0 t pc' gr vr P fl ps := e ▸ h

theorem tw2 : tailWords[2]'(by decide) = 0xa54040c3#32 := rfl
theorem tw3 : tailWords[3]'(by decide) = 0x91001000#32 := rfl
theorem tw4 : tailWords[4]'(by decide) = 0x65982062#32 := rfl
theorem tw5 : tailWords[5]'(by decide) = 0x25a51c00#32 := rfl
theorem tw6 : tailWords[6]'(by decide) = 0x54ffff81#32 := rfl
theorem tw0 : tailWords[0]'(by decide) = 0x25a51fe0#32 := rfl
theorem tw1 : tailWords[1]'(by decide) = 0xd503201f#32 := rfl

theorem iLD_ns : iLD ≠ .system false 0#16 := by intro h; cases h
theorem iADD_ns : iADD ≠ .system false 0#16 := by intro h; cases h
theorem iWL0_ns : iWL0 ≠ .system false 0#16 := by intro h; cases h
theorem iWL1_ns : iWL1 ≠ .system false 0#16 := by intro h; cases h
theorem iBNE_ns : iBNE ≠ .system false 0#16 := by intro h; cases h
theorem nop_ns : Instr.nop ≠ .system false 0#16 := by intro h; cases h

/-- One loop iteration `ld1w; add; fadda; whilelo` from `L` (`pcAt base 2`) to the `b.ne`
    (`pcAt base 6`), with `x0 = a`, `P0 = pK k` and the `k` active elements `ys`. -/
theorem iter [VmMeta VmExt] {prog : CpuProgram OsExt VmExt} {Q : CpuState OsExt VmExt → Prop}
    {s0 t : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState}
    (hc : TailCode s0.mem base) (a k : Nat) (p : BitVec 64) (hk : k ≤ 4)
    (h : Tr s0 t (pcAt base 2) gr vr (pK k) fl ps)
    (ha0 : gr 0#5 = BitVec.ofNat 64 a) (ha : BitVec.ofNat 64 a <<< 2 = BitVec.ofNat 64 (4 * a))
    (hadd : (AddWithCarry64 (BitVec.ofNat 64 a) 4#64 false).1 = BitVec.ofNat 64 (a + 4))
    (hp : gr 6#5 = p) (ys : List (BitVec 32)) (hys : ys.length = k)
    (hdata : ∀ e (he : e < ys.length), s0.mem.canRead (p + BitVec.ofNat 64 (4 * (a + e))) 4 = true ∧
      s0.mem.read32 (p + BitVec.ofNat 64 (4 * (a + e))) = ys[e])
    (hk' : ∀ u v3, Tr s0 u (pcAt base 6) (upd gr 0#5 (BitVec.ofNat 64 (a + 4)))
      (upd (upd vr 3#5 v3) 2#5 ((ys.foldl addStep ((vr 2#5).truncate 32, 0#32)).1.zeroExtend 128))
      (wlP (BitVec.ofNat 64 (a + 4)) (gr 5#5))
      (fl ||| (ys.foldl addStep ((vr 2#5).truncate 32, 0#32)).2)
      (wlPs (BitVec.ofNat 64 (a + 4)) (gr 5#5)) → StepReachesExt prog Q u) :
    StepReachesExt prog Q t := by
  -- ld1w
  have hf2 := fetch_of_tr h hc (by decide)
  rw [tw2] at hf2
  refine reach_base h.run hf2 dec2 decx2 iLD_ns ?_
  obtain ⟨v3, h1, hz⟩ := tr_ld h a k p hk rfl (by rw [ha0, ha]) hp
    (fun e he => (hdata e (by omega)).1)
  have h1 := h1.pc_eq (pcAt_succ base 2)
  -- add
  have hf3 := fetch_of_tr h1 hc (by decide)
  rw [tw3] at hf3
  refine reach_base h1.run hf3 dec3 decx3 iADD_ns ?_
  have h2 := (tr_add h1).pc_eq (pcAt_succ base 3)
  -- fadda
  have hf4 := fetch_of_tr h2 hc (by decide)
  rw [tw4] at hf4
  refine StepReachesExt.ext_step h2.run hf4 decx4 ?_
  have hz' : ∀ i (hi : i < ys.length),
      Sve.getZElem ((execInstPure iADD (execInstPure iLD t)).readZReg 3#5) (0 + i) 32 = ys[i] := by
    intro i hi
    rw [exec_add]
    show Sve.getZElem ((execInstPure iLD t).readZReg 3#5) (0 + i) 32 = ys[i]
    rw [Nat.zero_add, hz i (by omega), ite_eq_left (by omega), (hdata i hi).2]
  have h3 := (tr_fadda h2 k hk rfl ys hys hz').pc_eq (pcAt_succ base 4)
  -- whilelo p0.s, x0, x5
  have hf5 := fetch_of_tr h3 hc (by decide)
  rw [tw5] at hf5
  refine reach_base h3.run hf5 dec5 decx5 iWL1_ns ?_
  have hx : (execExt (.faddaS 0#3 3#5 2#5) (execInstPure iADD (execInstPure iLD t))).readReg64
      (Reg.fromZRBits 0#5) = BitVec.ofNat 64 (a + 4) := by
    show (execExt (.faddaS 0#3 3#5 2#5) (execInstPure iADD (execInstPure iLD t))).regs.read 0#5 = _
    rw [h3.regs 0#5]
    simp only [upd, ite_eq_left, ha0, hadd]
  have h4 := (tr_wl 0#5 h3 _ hx).pc_eq (pcAt_succ base 5)
  have hu3 : upd vr 3#5 v3 2#5 = vr 2#5 := rfl
  have hg5 : upd gr 0#5 (AddWithCarry64 (gr 0#5) 4#64 false).1 5#5 = gr 5#5 := rfl
  rw [hu3, hg5, ha0, hadd] at h4
  exact hk' _ v3 h4

theorem pc_back (base : BitVec 64) : pcAt base 6 + 0xfffffffffffffff0#64 = pcAt base 2 := by
  unfold pcAt
  rw [BitVec.add_assoc]
  congr 1

theorem wlPs_4_ne : ∀ n, n < 9 → ConditionHolds .NE (wlPs (BitVec.ofNat 64 (0 + 4)) (BitVec.ofNat 64 n)) =
    decide (4 < n) := by decide
theorem wlPs_8_ne : ∀ n, n < 9 → ConditionHolds .NE (wlPs (BitVec.ofNat 64 (4 + 4)) (BitVec.ofNat 64 n)) =
    false := by decide
theorem wlPs_4_exit : ∀ n, n < 9 → n ≤ 4 →
    wlPs (BitVec.ofNat 64 (0 + 4)) (BitVec.ofNat 64 n) = { n := false, z := true, c := true, v := false } := by
  decide
theorem wlPs_8_exit : ∀ n, n < 9 →
    wlPs (BitVec.ofNat 64 (4 + 4)) (BitVec.ofNat 64 n) = { n := false, z := true, c := true, v := false } := by
  decide
theorem wlP_0' : ∀ n, n < 9 → wlP (0#64) (BitVec.ofNat 64 n) = pK (min 4 n) := wlP_0
theorem wlP_4' : ∀ n, n < 9 → wlP (BitVec.ofNat 64 (0 + 4)) (BitVec.ofNat 64 n) = pK (n - 4) := wlP_4

theorem post_of_tr {s u : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {P : BitVec 256} {fl : BitVec 32} {ps : PState}
    {xs : List (BitVec 32)} {acc : BitVec 32}
    (h : Tr s u (pcAt base 7) gr vr P fl ps)
    (hgr0 : gr 0#5 = tailX0 xs.length) (hgr : ∀ i, i ≠ 0#5 → gr i = s.regs.read i)
    (hvr2 : vr 2#5 = (tailFold xs acc).1.zeroExtend 128)
    (hvr : ∀ i, i ≠ 2#5 → i ≠ 3#5 → vr i = s.vregs.read i)
    (hfl : fl = (tailFold xs acc).2) (hps : ps = { n := false, z := true, c := true, v := false }) :
    TailPost s base xs acc u :=
  ⟨h.run, h.pc, h.vl, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, (h.vregs 2#5).trans hvr2,
    by rw [h.fpsr, hfl], h.pst.trans hps, (h.regs 0#5).trans hgr0,
    fun i hi => (h.regs i).trans (hgr i hi), fun i h2 h3 => (h.vregs i).trans (hvr i h2 h3)⟩

theorem trunc_zext (x : BitVec 32) : (x.zeroExtend 128).truncate 32 = x := by
  simp [BitVec.truncate, BitVec.setWidth_setWidth_of_le]

set_option maxHeartbeats 1000000 in
/-- **The SVE128 tail block, full state** (statement `SveTailBlock` in `Spec.lean`). -/
theorem sveTailBlock : SveTailBlock := by
  intro OsExt VmExt _ prog s base xs acc p hpre
  obtain ⟨hrun, hpc, hvl, hc, hx0, hx5, hx6, hlen, hdata, hs2⟩ := hpre
  have hacc : (s.vregs.read 2#5).truncate 32 = acc := hs2
  -- entry
  have h0 : Tr s s (pcAt base 0) s.regs.read s.vregs.read (s.readPReg 0#4) 0#32 s.pstate :=
    ⟨hrun, by rw [hpc]; simp [pcAt], rfl, rfl, rfl, rfl, rfl, rfl, hvl, rfl, by simp, rfl,
      fun _ => rfl, fun _ => rfl⟩
  -- whilelo p0.s, xzr, x5
  have hf0 := fetch_of_tr h0 hc (by decide)
  rw [tw0] at hf0
  refine reach_base h0.run hf0 dec0 decx0 iWL0_ns ?_
  have h1 := (tr_wl 31#5 h0 0#64 rfl).pc_eq (pcAt_succ base 0)
  -- nop
  have hf1 := fetch_of_tr h1 hc (by decide)
  rw [tw1] at hf1
  refine reach_base h1.run hf1 dec1 decx1 nop_ns ?_
  have h2 := (tr_nop h1).pc_eq (pcAt_succ base 1)
  rw [hx5, wlP_0' xs.length (by omega)] at h2
  -- first iteration (`x0 = 0`)
  refine iter hc 0 (min 4 xs.length) p (by omega) h2 hx0 (by decide) (by decide) hx6 (xs.take 4)
    (by simp) (fun e he => by
      have he' : e < xs.length := by simp at he; omega
      have := hdata e he'
      simpa [List.getElem_take] using this) ?_
  intro u v3 hu
  rw [hx5] at hu
  -- b.ne L
  have hf6 := fetch_of_tr hu hc (by decide)
  rw [tw6] at hf6
  refine reach_base hu.run hf6 dec6 decx6 iBNE_ns ?_
  have hb := tr_bcond (0xfffffffffffffff0#64) hu
  rw [wlPs_4_ne xs.length (by omega)] at hb
  by_cases hn4 : 4 < xs.length
  · -- second iteration (`x0 = 4`)
    rw [decide_eq_true hn4, ite_eq_left rfl, pc_back, wlP_4' xs.length (by omega)] at hb
    refine iter hc 4 (xs.length - 4) p (by omega) hb rfl (by decide) (by decide) hx6 (xs.drop 4)
      (by simp) (fun e he => by
        have he' : 4 + e < xs.length := by simp at he; omega
        have := hdata (4 + e) he'
        simpa [List.getElem_drop] using this) ?_
    intro u' v3' hu'
    have hg5 : upd s.regs.read 0#5 (BitVec.ofNat 64 (0 + 4)) 5#5 = BitVec.ofNat 64 xs.length := hx5
    rw [hg5] at hu'
    have hf6' := fetch_of_tr hu' hc (by decide)
    rw [tw6] at hf6'
    refine reach_base hu'.run hf6' dec6 decx6 iBNE_ns ?_
    have hb' := tr_bcond (0xfffffffffffffff0#64) hu'
    rw [wlPs_8_ne xs.length (by omega), ite_eq_right (by decide), pcAt_succ,
      wlPs_8_exit xs.length (by omega)] at hb'
    refine StepReachesExt.here (post_of_tr hb' ?_ ?_ ?_ ?_ ?_ rfl)
    · simp [upd, tailX0, show ¬ xs.length ≤ 4 by omega]
    · intro i hi; simp [upd, hi]
    · simp only [upd, ite_eq_left, trunc_zext, ite_eq_right (show (2#5 : BitVec 5) ≠ 3#5 by decide), hacc]
      rw [tailFold, ← List.take_append_drop 4 xs, List.foldl_append, foldFlags (xs.drop 4)]
      simp
    · intro i h2 h3; simp [upd, h2, h3]
    · simp only [upd, ite_eq_left, trunc_zext, ite_eq_right (show (2#5 : BitVec 5) ≠ 3#5 by decide), hacc]
      rw [tailFold, ← List.take_append_drop 4 xs, List.foldl_append, foldFlags (xs.drop 4)]
      simp [BitVec.zero_or]
  · -- exit after one iteration
    rw [decide_eq_false hn4, ite_eq_right (by decide), pcAt_succ, wlPs_4_exit xs.length (by omega) (by omega)]
      at hb
    have htk : xs.take 4 = xs := List.take_of_length_le (by omega)
    refine StepReachesExt.here (post_of_tr hb ?_ ?_ ?_ ?_ ?_ rfl)
    · simp [upd, tailX0, show xs.length ≤ 4 by omega]
    · intro i hi; simp [upd, hi]
    · simp only [upd, ite_eq_left, htk, hacc, tailFold]
    · intro i h2 h3; simp [upd, h2, h3]
    · simp only [htk, hacc, tailFold, BitVec.zero_or]

end FPLean.Spikes.SveTail
