import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem

/-!
# Phase 2, stream A: `pro2`, `sideLp` (fields of `RegionFactsOpen`)

`StreamAPro1.lean` has `pro1`.
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-- Replace the last written register value by an equal one (keeps register files flat). -/
theorem tr_valA {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64} {vr : BitVec 5 → BitVec 128}
    {fl : BitVec 32} {ps : PState} {d : BitVec 5} {v v' : BitVec 64}
    (h : Tr s0 t pc (upd gr d v) vr fl ps) (e : v = v') : Tr s0 t pc (upd gr d v') vr fl ps := e ▸ h

/-- Look a literal register up in a chain of `upd`s. -/
macro "lk_strA" : tactic => `(tactic| simp (config := { decide := true }) only [upd, ↓reduceIte])

/-- `0x510–0x520`: `lp = 4`. -/
theorem sideLp_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x510 sideLpWords) :
    ∀ E, Region code E false
      (fun s => s.pc = E.pcOf 0x510 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ ceilLog2 E.m ≤ 19) (CutLp E) := by
  intro E s _ _ hm hs
  obtain ⟨hpc, hmid, _, hl⟩ := hs
  have hlp : E.lp = 4 := by simp only [Env.lp, levelPower, numLevels]; omega
  have hS : E.S = 16 := by simp only [Env.S, hlp]; rfl
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x510) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.moveWide .W64 .MOVZ (.gpr 11#5) 15#16 0)
  have h1 := (tr_movz h0 .W64 11#5 15#16).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.moveWide .W64 .MOVZ (.gpr 10#5) 16#16 0)
  have h2 := (tr_movz h1 .W64 10#5 16#16).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (.moveWide .W32 .MOVZ (.gpr 20#5) 4#16 0)
  have h3 := (tr_movz h2 .W32 20#5 4#16).pc_eq (pcAt_succ _ 2)
  bstep h3, hc, 3, (.moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0)
  have h4 := (tr_movz h3 .W64 0#5 4#16).pc_eq (pcAt_succ _ 3)
  bstep h4, hc, 4, (.b 0xfffffffffffffba8#64)
  have h5 := FPLean.Spikes.Integration.tr_b 0xfffffffffffffba8#64 h4
  refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [h5.mem]; exact frameOnly_refl _ _) fun i h1 h2 => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5.regs, upd_ne, upd_ne, upd_ne, upd_ne] <;> (rintro rfl; revert h1 h2; decide)
  · rw [h5.pc]; unfold pcAt Env.pcOf; bv_omega
  · simpa using mid_of_tr hmid h5
      (fun i hi => by rw [upd_ne, upd_ne, upd_ne, upd_ne] <;> (rintro rfl; revert hi; decide))
      (fun h => by cases h)
  · rw [h5.regs, hlp]; lk_strA
  · rw [h5.regs, hlp]; lk_strA
  · rw [h5.regs, hS]; lk_strA
  · rw [h5.regs, hS]; lk_strA

/-- `0x0b0–0x0c4`: `lp = ⌊CeilLog2 m / 4⌋`. -/
theorem pro2_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x0b0 pro2Words) :
    ∀ E, Region code E false
      (fun s => s.pc = E.pcOf 0x0b0 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ 19 < ceilLog2 E.m ∧
        s.regs.read 0#5 = BitVec.ofNat 64 (ceilLog2 E.m))
      (CutLp E) := by
  intro E s hv _ hm hs
  obtain ⟨hpc, hmid, _, hl, hx0⟩ := hs
  have hc56 := ceilLog2_le (m_lt E hv)
  have hlp : E.lp = ceilLog2 E.m / 2 ^ 2 := by simp only [Env.lp, levelPower, numLevels]; omega
  have hL : 5 ≤ E.lp ∧ E.lp ≤ 14 := by omega
  have hS : E.S = 2 ^ E.lp := rfl
  have hS14 : E.S ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hL.2
  have hS1 : 1 ≤ E.S := Nat.two_pow_pos _
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x0b0) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 0#5) 2 31)
  have h1 := (tr_bf h0 .SBFM 0#5 0#5 2 31 (v := BitVec.ofNat 64 E.lp) (by
    rw [hx0, hlp]; exact bf_sbfm31 _ (by omega) (by decide))).pc_eq (pcAt_succ _ 0)
  bstep h1, hc, 1, (.moveWide .W32 .MOVZ (.gpr 10#5) 1#16 0)
  have h2 := (tr_movz h1 .W32 10#5 1#16).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (.logicalShift .W32 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
  have h3 := (tr_valA (tr_movRw h2 20#5 0#5) (v' := BitVec.ofNat 64 E.lp) (by
    lk_strA; exact truncN (by omega))).pc_eq (pcAt_succ _ 2)
  bstep h3, hc, 3, (.dataProc2 .W32 .LSLV (.gpr 10#5) (.gpr 10#5) (.gpr 0#5))
  have h4 := (tr_valA (tr_lslvw h3 10#5 10#5 0#5) (v' := BitVec.ofNat 64 E.S) (by
    lk_strA; rw [hS]; obtain ⟨a, b⟩ := hL
    generalize E.lp = L at a b ⊢
    interval_cases L <;> rfl)).pc_eq (pcAt_succ _ 3)
  bstep h4, hc, 4, (.bitfield .W64 .SBFM (.gpr 10#5) (.gpr 10#5) 0 31)
  have h5 := (tr_bf h4 .SBFM 10#5 10#5 0 31 (v := BitVec.ofNat 64 E.S) (by
    lk_strA; have := bf_sbfm31 (BitVec.ofNat 64 E.S) (n := E.S) (lo := 0) (by omega) (by decide)
    rwa [Nat.pow_zero, Nat.div_one] at this)).pc_eq (pcAt_succ _ 4)
  bstep h5, hc, 5, (.addSubImm .W64 .SUB (.gpr 11#5) (.gpr 10#5) 1#12 false)
  have h6 := (tr_valA (tr_subI h5 11#5 10#5 1#12) (v' := BitVec.ofNat 64 (E.S - 1)) (by
    lk_strA; exact subN hS1)).pc_eq (pcAt_succ _ 5)
  refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [h6.mem]; exact frameOnly_refl _ _) fun i h1 h2 => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h6.regs, upd_ne, upd_ne, upd_ne, upd_ne, upd_ne, upd_ne] <;> (rintro rfl; revert h1 h2; decide)
  · rw [h6.pc]; unfold pcAt Env.pcOf; bv_omega
  · simpa using mid_of_tr hmid h6
      (fun i hi => by rw [upd_ne, upd_ne, upd_ne, upd_ne, upd_ne, upd_ne] <;> (rintro rfl; revert hi; decide))
      (fun h => by cases h)
  · rw [h6.regs]; lk_strA
  · rw [h6.regs]; lk_strA
  · rw [h6.regs]; lk_strA
  · rw [h6.regs]; lk_strA

end FPLean.Kernels.SVE128
