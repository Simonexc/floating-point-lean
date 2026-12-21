import FPLean.Trusted.ISAExt

/-!
# SVE state across arbitrary execution: `VL` is invariant (untrusted, proved)

Goal (a) of the SVE-state spike (`tasks/CP1_FIXES.md` item 6, Astra S5).

ProofLib's segment interface (`MachineRegs.ofState`, ground heap congruence) forgets `s.sve`
(`vendor/.../ProofLib/BV/Regs.lean:504–505`), so a `Reaches` segment proved with ProofLib says
nothing about `VL` at its end. We recover `VL` *outside* ProofLib, from the trusted semantics
alone:

* `execInstPure_vlLen`: **every** AlphaProof instruction (all `Instr` constructors, including the
  222 `SveInstr` forms) leaves `s.sve.vlLen` unchanged;
* `step_vlLen`: hence every `Arm64.Step` (including `SVC`, whose `evalSvcRel` havocs `Z`/`P`/`FFR`
  but keeps `vlLen`, and `halt_unmapped`), for any `CpuProgram`;
* `stepExt_vlLen`: and every `StepExt` (the trusted `FADD .4S` / `FADDA` add nothing to `vlLen`);
* `StepReaches.with_vlLen`, `StepReachesExt.with_vlLen`: any demonic-reachability fact can be
  strengthened to also record `vlLen = vlLen₀` at the target states. This is what lets a ProofLib
  segment (turned into `StepReaches`/`StepReachesExt` by adequacy) hand `VL = 128` to the next
  block, *without* touching ProofLib.

`P`/`FFR`: `execInstPure_pregs_of_not_sve` shows every non-SVE instruction leaves `P0..P15` and
`FFR` unchanged. This does **not** lift to a `StepReaches` invariant (an `SVC` havocs them by
design, `evalSvcRel`, and SVE instructions write them), and it is not needed for the flagship
tail: its first SVE instruction is `whilelo p0.s, xzr, x5`, which re-establishes `P0` from
general registers; `ld1w` writes all of `Z3`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 FPLean.Trusted

variable {OsExt VmExt : Type}

/-! ## Primitive state updates -/

section Prims

@[simp] theorem sve_writeReg64 (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).sve = s.sve := by cases r <;> rfl
@[simp] theorem sve_writeReg32 (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).sve = s.sve := by unfold CpuState.writeReg32; simp
@[simp] theorem sve_writeReg (s : CpuState OsExt VmExt) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).sve = s.sve := by unfold CpuState.writeReg; split <;> simp
@[simp] theorem sve_advancePC (s : CpuState OsExt VmExt) : s.advancePC.sve = s.sve := rfl
@[simp] theorem sve_setPC (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).sve = s.sve := rfl
@[simp] theorem sve_setPState (s : CpuState OsExt VmExt) (p : PState) :
    (s.setPState p).sve = s.sve := rfl
@[simp] theorem sve_setFpsr (s : CpuState OsExt VmExt) (p : BitVec 32) :
    (s.setFpsr p).sve = s.sve := rfl
@[simp] theorem sve_orFpsr (s : CpuState OsExt VmExt) (p : BitVec 32) :
    (s.orFpsr p).sve = s.sve := rfl
@[simp] theorem sve_setDit (s : CpuState OsExt VmExt) (p : Bool) : (s.setDit p).sve = s.sve := rfl
@[simp] theorem sve_setMem (s : CpuState OsExt VmExt) (p : Mem VmExt) : (s.setMem p).sve = s.sve :=
  rfl
@[simp] theorem sve_setStatus (s : CpuState OsExt VmExt) (p : ExecStatus) :
    (s.setStatus p).sve = s.sve := rfl
@[simp] theorem sve_stepExclOracle (s : CpuState OsExt VmExt) : s.stepExclOracle.sve = s.sve := rfl

@[simp] theorem vl_writeVReg128 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).sve.vlLen = s.sve.vlLen := rfl
@[simp] theorem vl_writeVReg64 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 64) :
    (s.writeVReg64 i v).sve.vlLen = s.sve.vlLen := rfl
@[simp] theorem vl_writeVReg32 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 32) :
    (s.writeVReg32 i v).sve.vlLen = s.sve.vlLen := rfl
@[simp] theorem vl_writeVReg16 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 16) :
    (s.writeVReg16 i v).sve.vlLen = s.sve.vlLen := rfl
@[simp] theorem vl_writeZReg (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 2048) :
    (s.writeZReg i v).sve.vlLen = s.sve.vlLen := rfl
@[simp] theorem vl_writePReg (s : CpuState OsExt VmExt) (i : BitVec 4) (v : BitVec 256) :
    (s.writePReg i v).sve.vlLen = s.sve.vlLen := rfl
@[simp] theorem vl_writeFfr (s : CpuState OsExt VmExt) (v : BitVec 256) :
    (s.writeFfr v).sve.vlLen = s.sve.vlLen := rfl

@[simp] theorem pregs_writeVReg128 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).sve.pregs = s.sve.pregs := rfl
@[simp] theorem pregs_writeVReg64 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 64) :
    (s.writeVReg64 i v).sve.pregs = s.sve.pregs := rfl
@[simp] theorem pregs_writeVReg32 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 32) :
    (s.writeVReg32 i v).sve.pregs = s.sve.pregs := rfl
@[simp] theorem pregs_writeVReg16 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 16) :
    (s.writeVReg16 i v).sve.pregs = s.sve.pregs := rfl
@[simp] theorem ffr_writeVReg128 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).sve.ffr = s.sve.ffr := rfl
@[simp] theorem ffr_writeVReg64 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 64) :
    (s.writeVReg64 i v).sve.ffr = s.sve.ffr := rfl
@[simp] theorem ffr_writeVReg32 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 32) :
    (s.writeVReg32 i v).sve.ffr = s.sve.ffr := rfl
@[simp] theorem ffr_writeVReg16 (s : CpuState OsExt VmExt) (i : BitVec 5) (v : BitVec 16) :
    (s.writeVReg16 i v).sve.ffr = s.sve.ffr := rfl

end Prims

/-! ## Loops and shared helpers that return states -/

theorem vl_simdLoadRegs (sz : SimdMemSize) (m : Mem VmExt) (k : Nat) (vt : BitVec 5)
    (ea : BitVec 64) (s : CpuState OsExt VmExt) :
    (simdLoadRegs sz m k vt ea s).sve.vlLen = s.sve.vlLen := by
  induction k generalizing vt ea s with
  | zero => rfl
  | succ k ih => simp only [simdLoadRegs, ih]; rfl

theorem pregs_simdLoadRegs (sz : SimdMemSize) (m : Mem VmExt) (k : Nat) (vt : BitVec 5)
    (ea : BitVec 64) (s : CpuState OsExt VmExt) :
    (simdLoadRegs sz m k vt ea s).sve.pregs = s.sve.pregs := by
  induction k generalizing vt ea s with
  | zero => rfl
  | succ k ih => simp only [simdLoadRegs]; exact ih _ _ _

theorem ffr_simdLoadRegs (sz : SimdMemSize) (m : Mem VmExt) (k : Nat) (vt : BitVec 5)
    (ea : BitVec 64) (s : CpuState OsExt VmExt) :
    (simdLoadRegs sz m k vt ea s).sve.ffr = s.sve.ffr := by
  induction k generalizing vt ea s with
  | zero => rfl
  | succ k ih => simp only [simdLoadRegs]; exact ih _ _ _

theorem vl_applySimdResult (s : CpuState OsExt VmExt) (rd : BitVec 5)
    (r : Except String (BitVec 128)) : (applySimdResult s rd r).sve.vlLen = s.sve.vlLen := by
  unfold applySimdResult; split <;> rfl

theorem vl_applySimdSatResult (s : CpuState OsExt VmExt) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    (applySimdSatResult s rd r f).sve.vlLen = s.sve.vlLen := by
  unfold applySimdSatResult; split <;> rfl

theorem pregs_applySimdResult (s : CpuState OsExt VmExt) (rd : BitVec 5)
    (r : Except String (BitVec 128)) : (applySimdResult s rd r).sve.pregs = s.sve.pregs := by
  unfold applySimdResult; split <;> rfl

theorem ffr_applySimdResult (s : CpuState OsExt VmExt) (rd : BitVec 5)
    (r : Except String (BitVec 128)) : (applySimdResult s rd r).sve.ffr = s.sve.ffr := by
  unfold applySimdResult; split <;> rfl

theorem pregs_applySimdSatResult (s : CpuState OsExt VmExt) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    (applySimdSatResult s rd r f).sve.pregs = s.sve.pregs := by
  unfold applySimdSatResult; split <;> rfl

theorem ffr_applySimdSatResult (s : CpuState OsExt VmExt) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    (applySimdSatResult s rd r f).sve.ffr = s.sve.ffr := by
  unfold applySimdSatResult; split <;> rfl

theorem vl_execLd1Normal [VmMeta VmExt] (es msz : SveElemSize) (signed : Bool) (pg : BitVec 3)
    (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1Normal es msz signed pg zt addr s).sve.vlLen = s.sve.vlLen := by
  unfold Sve.execLd1Normal; try dsimp only
  split <;> rfl

theorem vl_execLd1 [VmMeta VmExt] (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1 kind es msz signed pg zt addr s).sve.vlLen = s.sve.vlLen := by
  unfold Sve.execLd1; split
  · exact vl_execLd1Normal ..
  · exact vl_execLd1Normal ..
  · rfl
  · rfl

theorem vl_execSt1 [VmMeta VmExt] (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execSt1 es msz pg zt addr s).sve.vlLen = s.sve.vlLen := by
  unfold Sve.execSt1; try dsimp only
  (repeat' split) <;> rfl

theorem vl_execLd1rq [VmMeta VmExt] (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1rq es pg zt addr s).sve.vlLen = s.sve.vlLen := by
  unfold Sve.execLd1rq; try dsimp only
  (repeat' split) <;> rfl

theorem vl_execLdN_goRegs (zt : BitVec 5) (f : Nat → Option (BitVec 2048))
    (s : CpuState OsExt VmExt) :
    ∀ rem r (cur : CpuState OsExt VmExt), cur.sve.vlLen = s.sve.vlLen →
      ∀ t, Sve.execLdN.goRegs zt f rem r cur = some t → t.sve.vlLen = s.sve.vlLen := by
  intro rem
  induction rem with
  | zero => intro r cur h t ht; cases ht; exact h
  | succ k ih =>
    intro r cur h t ht
    unfold Sve.execLdN.goRegs at ht
    split at ht
    · cases ht
    · exact ih _ _ (by rw [vl_writeZReg]; exact h) t ht

theorem vl_execLdN [VmMeta VmExt] (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLdN nreg es pg zt addr s).sve.vlLen = s.sve.vlLen := by
  unfold Sve.execLdN
  try dsimp only
  split
  · rfl
  · next s' h => exact vl_execLdN_goRegs _ _ s _ _ s rfl s' h

theorem vl_execStN [VmMeta VmExt] (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execStN nreg es pg zt addr s).sve.vlLen = s.sve.vlLen := by
  unfold Sve.execStN; try dsimp only
  (repeat' split) <;> rfl

/-! ## The three SVE evaluator groups -/

/-- `o` is `none`, or a state with the `vlLen` of `s`. -/
def OptVl (s : CpuState OsExt VmExt) : Option (CpuState OsExt VmExt) → Prop
  | some t => t.sve.vlLen = s.sve.vlLen
  | none => True

@[simp] theorem optVl_some (s t : CpuState OsExt VmExt) :
    OptVl s (some t) ↔ t.sve.vlLen = s.sve.vlLen := Iff.rfl
@[simp] theorem optVl_none (s : CpuState OsExt VmExt) : OptVl s none ↔ True := Iff.rfl

/-- Close a `vlLen` goal by rewriting with the primitive lemmas (no case split on values). -/
macro "vl_simp" : tactic => `(tactic|
  (simp only [optVl_some, optVl_none, sve_writeReg64,
    sve_writeReg32, sve_writeReg, vl_writeVReg128, vl_writeVReg64, vl_writeVReg32, vl_writeVReg16,
    vl_writeZReg, vl_writePReg, vl_writeFfr, sve_advancePC, sve_setPC, sve_setPState, sve_setFpsr,
    sve_orFpsr, sve_setDit, sve_setMem, sve_setStatus, sve_stepExclOracle, vl_simdLoadRegs,
    vl_applySimdResult, vl_applySimdSatResult,
    apply_ite (fun t : CpuState _ _ => t.sve.vlLen), ite_self, vl_execLd1, vl_execSt1,
    vl_execLd1rq, vl_execLdN, vl_execStN]; done))

set_option maxHeartbeats 8000000 in
theorem vl_execMemOrCtrl [VmMeta VmExt] (op : SveInstr) (s : CpuState OsExt VmExt) :
    OptVl s (Sve.execMemOrCtrl? op s) := by
  cases op
  all_goals (unfold Sve.execMemOrCtrl?; dsimp only)
  all_goals (try vl_simp)
  all_goals (repeat' split)
  all_goals (first | vl_simp | rfl | trivial)

set_option maxHeartbeats 8000000 in
theorem vl_execArith (op : SveInstr) (s : CpuState OsExt VmExt) :
    OptVl s (Sve.execArith? op s) := by
  cases op
  all_goals (unfold Sve.execArith?; dsimp only)
  all_goals (try vl_simp)
  all_goals (repeat' split)
  all_goals (first | vl_simp | rfl | trivial)

set_option maxHeartbeats 8000000 in
theorem vl_execFp (op : SveInstr) (s : CpuState OsExt VmExt) :
    OptVl s (Sve.execFp? op s) := by
  cases op
  all_goals (unfold Sve.execFp?; dsimp only)
  all_goals (try vl_simp)
  all_goals (repeat' split)
  all_goals (first | vl_simp | rfl | trivial)

theorem vl_execSveInst [VmMeta VmExt] (op : SveInstr) (s : CpuState OsExt VmExt) :
    (execSveInst op s).sve.vlLen = s.sve.vlLen := by
  have h1 := vl_execMemOrCtrl op s
  have h2 := vl_execArith op s
  have h3 := vl_execFp op s
  unfold execSveInst
  split
  · next t h => rw [h] at h1; exact h1
  · split
    · next t h => rw [h] at h2; exact h2
    · split
      · next t h => rw [h] at h3; exact h3
      · rfl

/-! ## Every instruction, every step -/

set_option maxHeartbeats 8000000 in
/-- **Every AlphaProof instruction preserves the vector length.** -/
theorem execInstPure_vlLen [VmMeta VmExt] (inst : Instr) (s : CpuState OsExt VmExt) :
    (execInstPure inst s).sve.vlLen = s.sve.vlLen := by
  cases inst
  case sve op => exact vl_execSveInst op s
  case simdThreeSame q u size rm opcode rn rd =>
    rcases (by decide : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2) size with
      rfl | rfl | rfl | rfl <;> cases u
    all_goals simp (config := {decide := true}) only [execInstPure]
    all_goals (try vl_simp)
    all_goals (repeat' split)
    all_goals (first | vl_simp | rfl)
  all_goals simp only [execInstPure, execAddSubImm, execLogicalImm, execLogicalShift,
    execAddSubShift, execAddSubExt, execAddSubCarry, execCondCompare, execLdr, execLdrLit, execStr,
    execLdp, execStp, execMoveWide, execBitfield, execCondSelect, execDataProc1, execDataProc2,
    execDataProc3, applySimdResult, applySimdSatResult]
  all_goals (try vl_simp)
  all_goals (repeat' split)
  all_goals (first | vl_simp | rfl)

/-- Close a `pregs`/`ffr` goal (non-SVE instructions). -/
macro "pf_simp" : tactic => `(tactic|
  (simp only [sve_writeReg64, sve_writeReg32, sve_writeReg,
    pregs_writeVReg128, pregs_writeVReg64, pregs_writeVReg32, pregs_writeVReg16, ffr_writeVReg128,
    ffr_writeVReg64, ffr_writeVReg32, ffr_writeVReg16, sve_advancePC, sve_setPC, sve_setPState,
    sve_setFpsr, sve_orFpsr, sve_setDit, sve_setMem, sve_setStatus, sve_stepExclOracle,
    pregs_simdLoadRegs, ffr_simdLoadRegs, pregs_applySimdResult, ffr_applySimdResult,
    pregs_applySimdSatResult, ffr_applySimdSatResult,
    apply_ite (fun t : CpuState _ _ => t.sve.pregs), apply_ite (fun t : CpuState _ _ => t.sve.ffr),
    ite_self, and_self]; done))

set_option maxHeartbeats 8000000 in
/-- Every **non-SVE** instruction leaves `P0..P15` and `FFR` unchanged (it may clear `Z[127+:]`
    through `V` writes). -/
theorem execInstPure_pregs_of_not_sve [VmMeta VmExt] (inst : Instr) (s : CpuState OsExt VmExt)
    (h : ∀ op, inst ≠ .sve op) :
    (execInstPure inst s).sve.pregs = s.sve.pregs ∧ (execInstPure inst s).sve.ffr = s.sve.ffr := by
  cases inst
  case sve op => exact absurd rfl (h op)
  case simdThreeSame q u size rm opcode rn rd =>
    rcases (by decide : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2) size with
      rfl | rfl | rfl | rfl <;> cases u
    all_goals simp (config := {decide := true}) only [execInstPure]
    all_goals (try pf_simp)
    all_goals (repeat' split)
    all_goals (first | pf_simp | exact ⟨rfl, rfl⟩)
  all_goals simp only [execInstPure, execAddSubImm, execLogicalImm, execLogicalShift,
    execAddSubShift, execAddSubExt, execAddSubCarry, execCondCompare, execLdr, execLdrLit, execStr,
    execLdp, execStp, execMoveWide, execBitfield, execCondSelect, execDataProc1, execDataProc2,
    execDataProc3, applySimdResult, applySimdSatResult]
  all_goals (try pf_simp)
  all_goals (repeat' split)
  all_goals (first | pf_simp | exact ⟨rfl, rfl⟩)

/-- Every `Arm64.Step` preserves `vlLen` (any `CpuProgram`; `SVC` by `evalSvcRel`'s own clause). -/
theorem step_vlLen [VmMeta VmExt] {prog : CpuProgram OsExt VmExt} {s s' : CpuState OsExt VmExt}
    (h : Step prog s s') : s'.sve.vlLen = s.sve.vlLen := by
  cases h with
  | exec _ _ _ => exact execInstPure_vlLen _ _
  | exec_svc _ _ hsvc =>
    obtain ⟨_, _, _, hvl, rfl⟩ := hsvc
    exact hvl
  | halt_unmapped _ _ => rfl

theorem execExt_vlLen (i : ExtInstr) (s : CpuState OsExt VmExt) :
    (execExt i s).sve.vlLen = s.sve.vlLen := by
  cases i <;> rfl

/-- Every `StepExt` preserves `vlLen`. -/
theorem stepExt_vlLen [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {s s' : CpuState OsExt VmExt} (h : StepExt prog s s') : s'.sve.vlLen = s.sve.vlLen := by
  cases h with
  | base _ hs => exact step_vlLen hs
  | ext _ _ _ => exact execExt_vlLen _ _

/-! ## Strengthening reachability with `VL` -/

/-- Any `StepReaches` fact also records the starting `vlLen` at its target states. -/
theorem StepReaches.with_vlLen [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {done : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt} (h : StepReaches prog done s) :
    StepReaches prog (fun t => done t ∧ t.sve.vlLen = s.sve.vlLen) s := by
  induction h with
  | here hd => exact StepReaches.here ⟨hd, rfl⟩
  | @step s hrun hprog hnext ih =>
    refine StepReaches.step hrun hprog fun s' hs' => ?_
    have := ih s' hs'
    rw [step_vlLen hs'] at this
    exact this

/-- Any `StepReachesExt` fact also records the starting `vlLen` at its target states. -/
theorem StepReachesExt.with_vlLen [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {done : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt}
    (h : StepReachesExt prog done s) :
    StepReachesExt prog (fun t => done t ∧ t.sve.vlLen = s.sve.vlLen) s := by
  induction h with
  | here hd => exact StepReachesExt.here ⟨hd, rfl⟩
  | @step s hrun hprog hnext ih =>
    refine StepReachesExt.step hrun hprog fun s' hs' => ?_
    have := ih s' hs'
    rw [stepExt_vlLen hs'] at this
    exact this

end FPLean.Spikes.SveTail
