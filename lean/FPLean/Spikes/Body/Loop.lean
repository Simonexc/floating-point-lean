-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Block

/-!
# Spike A, extension: all iterations of the inner loop (untrusted, proved)

`bodyLoop`: from the loop head at row `r` with `x5 = x0 + 128 m` (`m ≥ 1` rows left, no address
wrap-around), the loop runs `m` iterations of `bodyIter` and exits at `0x33dc574` with the
model's level-0 accumulators `Schedule.addRows 32 acc r m`. This is the
`acc[0] += rows` part of one block of `Schedule.blocks` (one block is `2 ^ lp` rows), by induction
on `m`, gluing `bodyIter` to itself with `StepReachesExt.trans`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.Body

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail

/-- FPSR flags of `m` row steps from row `r`. -/
def loopFlags (x : Nat → BitVec 32) : List SumTree → Nat → Nat → BitVec 32
  | _, _, 0 => 0#32
  | acc, r, m + 1 => rowFlags x acc r ||| loopFlags x (addRows 32 acc r 1) (r + 1) m

theorem addRows_succ' (acc : List SumTree) (r m : Nat) :
    addRows 32 acc r (m + 1) = addRows 32 (addRows 32 acc r 1) (r + 1) m := rfl

theorem addRows_length (acc : List SumTree) (r : Nat) (hl : acc.length = 32) :
    (addRows 32 acc r 1).length = 32 := by
  simp [addRows, addVec, rowLeaves, hl]

/-- Exit of the inner loop after `m` rows. -/
structure LoopPost {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (base p : BitVec 64)
    (x : Nat → BitVec 32) (acc : List SumTree) (r m : Nat) (u : CpuState OsExt VmExt) : Prop where
  run : u.status = .Running
  pc : u.pc = pcAt base 17
  mem : u.mem = s.mem
  os : u.os = s.os
  tp : u.tpidrEl0 = s.tpidrEl0
  ex : u.exclFails = s.exclFails
  dit : u.dit = s.dit
  sp : u.sp = s.sp
  vl : u.sve.vlLen = s.sve.vlLen
  x0 : u.regs.read 0#5 = p + BitVec.ofNat 64 (128 * m)
  regs : ∀ i, i ≠ 0#5 → u.regs.read i = s.regs.read i
  accs : ∀ k, k < 8 → u.vregs.read (accReg k) = accV x (addRows 32 acc r m) k
  vregs : ∀ i, bodyWrites i = false → u.vregs.read i = s.vregs.read i
  fpsr : u.fpsr = s.fpsr ||| loopFlags x acc r m
  pst : u.pstate = AtomSep.subPState (p + BitVec.ofNat 64 (128 * m)) (s.regs.read 5#5)

theorem addr_row (p : BitVec 64) (j : Nat) :
    p + 0x80#64 + BitVec.ofNat 64 (128 * j) = p + BitVec.ofNat 64 (128 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]

/-- **The inner loop**, `m ≥ 1` iterations. -/
theorem bodyLoop {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (base : BitVec 64)
    (x : Nat → BitVec 32) :
    ∀ (m : Nat) (s : CpuState OsExt VmExt) (p : BitVec 64) (acc : List SumTree) (r : Nat),
      0 < m → 128 * m < 2 ^ 64 → acc.length = 32 →
      s.status = .Running → s.pc = base → BodyCode s.mem base → s.regs.read 0#5 = p →
      s.regs.read 5#5 = p + BitVec.ofNat 64 (128 * m) →
      (∀ k, k < 8 → s.vregs.read (accReg k) = accV x acc k) →
      (∀ j k, j < m → k < 8 →
        s.mem.canRead (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) 16 = true ∧
        s.mem.read128 (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) = rowV x (r + j) k) →
      StepReachesExt prog (LoopPost s base p x acc r m) s := by
  intro m
  induction m with
  | zero => intro _ _ _ _ h; omega
  | succ m ih =>
    intro s p acc r _ hm hl hrun hpc hc hx0 hx5 hacc hdata
    have hpre : BodyPre s base p x acc r :=
      ⟨hrun, hpc, hc, hx0, hacc, fun k hk => by
        have := hdata 0 k (by omega) hk
        simpa using this⟩
    refine StepReachesExt.trans (bodyIter OsExt VmExt prog s base p x acc r hl hpre) fun u hu => ?_
    have hwrap : ∀ j, j ≤ m + 1 → (BitVec.ofNat 64 (128 * j)).toNat = 128 * j := fun j hj => by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hm0 : m = 0
    · -- last iteration: exit
      subst hm0
      have he : p + 0x80#64 = s.regs.read 5#5 := by rw [hx5]
      refine StepReachesExt.here ⟨hu.run, ?_, hu.mem, hu.os, hu.tp, hu.ex, hu.dit, hu.sp, hu.vl,
        hu.x0, hu.regs, hu.accs, hu.vregs, ?_, ?_⟩
      · rw [hu.pc]; simp only [he, ↓reduceIte]
      · rw [hu.fpsr]; simp [loopFlags]
      · exact hu.pst
    · -- loop back
      have hne : p + 0x80#64 ≠ s.regs.read 5#5 := by
        rw [hx5]; intro h
        have h1 : (0x80#64 : BitVec 64) = BitVec.ofNat 64 (128 * (m + 1)) := by
          have := congrArg (· - p) h
          simpa using this
        have h' := congrArg BitVec.toNat h1
        rw [hwrap (m + 1) (by omega)] at h'
        simp at h'; omega
      have hk := ih u (p + 0x80#64) (addRows 32 acc r 1) (r + 1) (by omega) (by omega)
        (addRows_length acc r hl) hu.run (by rw [hu.pc]; simp only [hne, ↓reduceIte]) (by rw [hu.mem]; exact hc)
        hu.x0 (by rw [hu.regs 5#5 (by decide), hx5, addr_row]) hu.accs (fun j k hj hk => by
          rw [hu.mem, addr_row, show r + 1 + j = r + (j + 1) by omega]
          exact hdata (j + 1) k (by omega) hk)
      refine StepReachesExt.trans hk fun v hv => StepReachesExt.here ?_
      refine ⟨hv.run, hv.pc, hv.mem.trans hu.mem, hv.os.trans hu.os, hv.tp.trans hu.tp,
        hv.ex.trans hu.ex, hv.dit.trans hu.dit, hv.sp.trans hu.sp, hv.vl.trans hu.vl, ?_,
        fun i hi => (hv.regs i hi).trans (hu.regs i hi), hv.accs,
        fun i hi => (hv.vregs i hi).trans (hu.vregs i hi), ?_, ?_⟩
      · rw [hv.x0, addr_row]
      · rw [hv.fpsr, hu.fpsr, loopFlags, BitVec.or_assoc]
      · rw [hv.pst, hu.regs 5#5 (by decide), addr_row]
