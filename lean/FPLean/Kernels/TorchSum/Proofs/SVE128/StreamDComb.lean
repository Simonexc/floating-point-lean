import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem
import FPLean.Kernels.TorchSum.Proofs.SVE128.KitLoop

/-!
# Phase 2, stream D: `comb2` (`0x324–0x394`)
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

namespace StreamD

/-- `keep_of_eq` when `x0` and `x5` changed. -/
theorem keep_of_eq5 {E : Env} {b : Bool} {s t : State} (hm : t.mem = s.mem)
    (hr : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 5#5 → t.regs.read i = s.regs.read i) : Keep E b s t where
  perm a := by rw [hm]
  mread a := by rw [hm]
  lazy a := by rw [hm]
  bytes a _ _ := by rw [hm]
  hi i h1 _ := hr i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)

end StreamD

open StreamD

/-- `0x324–0x394`: the final combine (24 vector `FADD`s) and the vector-tail test. -/
theorem comb2_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x324 comb2Words) :
    ∀ E l0 a f, Region code E false (CutComb2 E l0 a f) fun t =>
      if 0 < E.nT then CutVt E (combine l0 a) (f ||| combFlags E.x l0 a) t
      else CutPs E 0x52c (combine l0 a) (f ||| combFlags E.x l0 a) t := by
  intro E l0 a f s hv _ hm hs
  obtain ⟨hpc, hmid, hlv, hl, hv0, hv1, hv2, hv3⟩ := hs
  obtain ⟨_, n1, n2, n3⟩ := hlv
  have m1 : (addVec l0 a.l1).length = 32 := addVec_length _ _ hl n1
  have m2 : (addVec (addVec l0 a.l1) a.l2).length = 32 := addVec_length _ _ m1 n2
  have m3 : (combine l0 a).length = 32 := addVec_length _ _ m2 n3
  have hm56 := m_lt E hv
  obtain ⟨d, hd8, hq, hnT⟩ := q_split E
  have r00 : s.vregs.read 0#5 = accV E.x l0 0 := hv0 0 (by decide)
  have r01 : s.vregs.read 1#5 = accV E.x l0 1 := hv0 1 (by decide)
  have r02 : s.vregs.read 4#5 = accV E.x l0 2 := hv0 2 (by decide)
  have r03 : s.vregs.read 2#5 = accV E.x l0 3 := hv0 3 (by decide)
  have r04 : s.vregs.read 5#5 = accV E.x l0 4 := hv0 4 (by decide)
  have r05 : s.vregs.read 6#5 = accV E.x l0 5 := hv0 5 (by decide)
  have r06 : s.vregs.read 7#5 = accV E.x l0 6 := hv0 6 (by decide)
  have r07 : s.vregs.read 3#5 = accV E.x l0 7 := hv0 7 (by decide)
  have r10 : s.vregs.read 13#5 = accV E.x a.l1 0 := hv1 0 (by decide) (by simp)
  have r11 : s.vregs.read 14#5 = accV E.x a.l1 1 := hv1 1 (by decide) (by simp)
  have r12 : s.vregs.read 15#5 = accV E.x a.l1 2 := hv1 2 (by decide) (by simp)
  have r13 : s.vregs.read 16#5 = accV E.x a.l1 3 := hv1 3 (by decide) (by simp)
  have r14 : s.vregs.read 17#5 = accV E.x a.l1 4 := hv1 4 (by decide) (by simp)
  have r15 : s.vregs.read 18#5 = accV E.x a.l1 5 := hv1 5 (by decide) (by simp)
  have r16 : s.vregs.read 19#5 = accV E.x a.l1 6 := hv1 6 (by decide) (by simp)
  have r17 : s.vregs.read 12#5 = accV E.x a.l1 7 := hv1 7 (by decide) (by simp)
  have r20 : s.vregs.read 25#5 = accV E.x a.l2 0 := hv2 0 (by decide) (by simp)
  have r21 : s.vregs.read 20#5 = accV E.x a.l2 1 := hv2 1 (by decide) (by simp)
  have r22 : s.vregs.read 21#5 = accV E.x a.l2 2 := hv2 2 (by decide) (by simp)
  have r23 : s.vregs.read 11#5 = accV E.x a.l2 3 := hv2 3 (by decide) (by simp)
  have r24 : s.vregs.read 24#5 = accV E.x a.l2 4 := hv2 4 (by decide) (by simp)
  have r25 : s.vregs.read 23#5 = accV E.x a.l2 5 := hv2 5 (by decide) (by simp)
  have r26 : s.vregs.read 22#5 = accV E.x a.l2 6 := hv2 6 (by decide) (by simp)
  have r27 : s.vregs.read 8#5 = accV E.x a.l2 7 := hv2 7 (by decide) (by simp)
  have r30 : s.vregs.read 27#5 = accV E.x a.l3 0 := hv3 0 (by decide) (by simp)
  have r31 : s.vregs.read 28#5 = accV E.x a.l3 1 := hv3 1 (by decide) (by simp)
  have r32 : s.vregs.read 26#5 = accV E.x a.l3 2 := hv3 2 (by decide) (by simp)
  have r33 : s.vregs.read 29#5 = accV E.x a.l3 3 := hv3 3 (by decide) (by simp)
  have r34 : s.vregs.read 9#5 = accV E.x a.l3 4 := hv3 4 (by decide) (by simp)
  have r35 : s.vregs.read 31#5 = accV E.x a.l3 5 := hv3 5 (by decide) (by simp)
  have r36 : s.vregs.read 30#5 = accV E.x a.l3 6 := hv3 6 (by decide) (by simp)
  have r37 : s.vregs.read 10#5 = accV E.x a.l3 7 := hv3 7 (by decide) (by simp)
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x324) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 13#5) (.gpr 9#5) .LSL 0)
  have h1 := (tr_addR' h0 5#5 13#5 9#5 0).pc_eq (pcAt_succ _ 0)
  refine StepReachesExt.ext_step (i := .faddV4S 13#5 0#5 0#5) (Tr.run h1) (fetch_tr h1 (hc 1 (by decide))) (by decide) ?_
  have h2 := (tr_fold h1 13#5 0#5 0#5 E.x l0 a.l1 0 hl n1 (by decide)
    (by first | exact r00 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r00))
    (by first | exact r10 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r10))).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0)
  have h3 := (tr_movR' h2 0#5 8#5).pc_eq (pcAt_succ _ 2)
  refine StepReachesExt.ext_step (i := .faddV4S 14#5 1#5 13#5) (Tr.run h3) (fetch_tr h3 (hc 3 (by decide))) (by decide) ?_
  have h4 := (tr_fold h3 14#5 1#5 13#5 E.x l0 a.l1 1 hl n1 (by decide)
    (by first | exact r01 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r01))
    (by first | exact r11 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r11))).pc_eq (pcAt_succ _ 3)
  refine StepReachesExt.ext_step (i := .faddV4S 15#5 4#5 4#5) (Tr.run h4) (fetch_tr h4 (hc 4 (by decide))) (by decide) ?_
  have h5 := (tr_fold h4 15#5 4#5 4#5 E.x l0 a.l1 2 hl n1 (by decide)
    (by first | exact r02 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r02))
    (by first | exact r12 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r12))).pc_eq (pcAt_succ _ 4)
  refine StepReachesExt.ext_step (i := .faddV4S 16#5 2#5 14#5) (Tr.run h5) (fetch_tr h5 (hc 5 (by decide))) (by decide) ?_
  have h6 := (tr_fold h5 16#5 2#5 14#5 E.x l0 a.l1 3 hl n1 (by decide)
    (by first | exact r03 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r03))
    (by first | exact r13 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r13))).pc_eq (pcAt_succ _ 5)
  refine StepReachesExt.ext_step (i := .faddV4S 17#5 5#5 15#5) (Tr.run h6) (fetch_tr h6 (hc 6 (by decide))) (by decide) ?_
  have h7 := (tr_fold h6 17#5 5#5 15#5 E.x l0 a.l1 4 hl n1 (by decide)
    (by first | exact r04 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r04))
    (by first | exact r14 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r14))).pc_eq (pcAt_succ _ 6)
  refine StepReachesExt.ext_step (i := .faddV4S 18#5 6#5 6#5) (Tr.run h7) (fetch_tr h7 (hc 7 (by decide))) (by decide) ?_
  have h8 := (tr_fold h7 18#5 6#5 6#5 E.x l0 a.l1 5 hl n1 (by decide)
    (by first | exact r05 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r05))
    (by first | exact r15 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r15))).pc_eq (pcAt_succ _ 7)
  refine StepReachesExt.ext_step (i := .faddV4S 19#5 7#5 2#5) (Tr.run h8) (fetch_tr h8 (hc 8 (by decide))) (by decide) ?_
  have h9 := (tr_fold h8 19#5 7#5 2#5 E.x l0 a.l1 6 hl n1 (by decide)
    (by first | exact r06 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r06))
    (by first | exact r16 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r16))).pc_eq (pcAt_succ _ 8)
  refine StepReachesExt.ext_step (i := .faddV4S 12#5 3#5 1#5) (Tr.run h9) (fetch_tr h9 (hc 9 (by decide))) (by decide) ?_
  have h10 := (tr_fold h9 12#5 3#5 1#5 E.x l0 a.l1 7 hl n1 (by decide)
    (by first | exact r07 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r07))
    (by first | exact r17 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r17))).pc_eq (pcAt_succ _ 9)
  refine StepReachesExt.ext_step (i := .faddV4S 11#5 14#5 5#5) (Tr.run h10) (fetch_tr h10 (hc 10 (by decide))) (by decide) ?_
  have h11 := (tr_fold h10 11#5 14#5 5#5 E.x (addVec l0 a.l1) a.l2 3 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r23 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r23))).pc_eq (pcAt_succ _ 10)
  refine StepReachesExt.ext_step (i := .faddV4S 25#5 0#5 0#5) (Tr.run h11) (fetch_tr h11 (hc 11 (by decide))) (by decide) ?_
  have h12 := (tr_fold h11 25#5 0#5 0#5 E.x (addVec l0 a.l1) a.l2 0 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r20 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r20))).pc_eq (pcAt_succ _ 11)
  refine StepReachesExt.ext_step (i := .faddV4S 23#5 6#5 11#5) (Tr.run h12) (fetch_tr h12 (hc 12 (by decide))) (by decide) ?_
  have h13 := (tr_fold h12 23#5 6#5 11#5 E.x (addVec l0 a.l1) a.l2 5 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r25 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r25))).pc_eq (pcAt_succ _ 12)
  refine StepReachesExt.ext_step (i := .faddV4S 8#5 1#5 1#5) (Tr.run h13) (fetch_tr h13 (hc 13 (by decide))) (by decide) ?_
  have h14 := (tr_fold h13 8#5 1#5 1#5 E.x (addVec l0 a.l1) a.l2 7 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r27 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r27))).pc_eq (pcAt_succ _ 13)
  refine StepReachesExt.ext_step (i := .faddV4S 20#5 13#5 3#5) (Tr.run h14) (fetch_tr h14 (hc 14 (by decide))) (by decide) ?_
  have h15 := (tr_fold h14 20#5 13#5 3#5 E.x (addVec l0 a.l1) a.l2 1 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r21 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r21))).pc_eq (pcAt_succ _ 14)
  refine StepReachesExt.ext_step (i := .faddV4S 21#5 4#5 4#5) (Tr.run h15) (fetch_tr h15 (hc 15 (by decide))) (by decide) ?_
  have h16 := (tr_fold h15 21#5 4#5 4#5 E.x (addVec l0 a.l1) a.l2 2 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r22 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r22))).pc_eq (pcAt_succ _ 15)
  refine StepReachesExt.ext_step (i := .faddV4S 24#5 15#5 7#5) (Tr.run h16) (fetch_tr h16 (hc 16 (by decide))) (by decide) ?_
  have h17 := (tr_fold h16 24#5 15#5 7#5 E.x (addVec l0 a.l1) a.l2 4 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r24 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r24))).pc_eq (pcAt_succ _ 16)
  refine StepReachesExt.ext_step (i := .faddV4S 22#5 2#5 2#5) (Tr.run h17) (fetch_tr h17 (hc 17 (by decide))) (by decide) ?_
  have h18 := (tr_fold h17 22#5 2#5 2#5 E.x (addVec l0 a.l1) a.l2 6 m1 n2 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r26 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r26))).pc_eq (pcAt_succ _ 17)
  refine StepReachesExt.ext_step (i := .faddV4S 27#5 0#5 0#5) (Tr.run h18) (fetch_tr h18 (hc 18 (by decide))) (by decide) ?_
  have h19 := (tr_fold h18 27#5 0#5 0#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 0 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r30 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r30))).pc_eq (pcAt_succ _ 18)
  refine StepReachesExt.ext_step (i := .faddV4S 28#5 3#5 3#5) (Tr.run h19) (fetch_tr h19 (hc 19 (by decide))) (by decide) ?_
  have h20 := (tr_fold h19 28#5 3#5 3#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 1 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r31 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r31))).pc_eq (pcAt_succ _ 19)
  refine StepReachesExt.ext_step (i := .faddV4S 26#5 4#5 6#5) (Tr.run h20) (fetch_tr h20 (hc 20 (by decide))) (by decide) ?_
  have h21 := (tr_fold h20 26#5 4#5 6#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 2 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r32 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r32))).pc_eq (pcAt_succ _ 20)
  refine StepReachesExt.ext_step (i := .faddV4S 29#5 5#5 5#5) (Tr.run h21) (fetch_tr h21 (hc 21 (by decide))) (by decide) ?_
  have h22 := (tr_fold h21 29#5 5#5 5#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 3 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r33 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r33))).pc_eq (pcAt_succ _ 21)
  refine StepReachesExt.ext_step (i := .faddV4S 9#5 7#5 7#5) (Tr.run h22) (fetch_tr h22 (hc 22 (by decide))) (by decide) ?_
  have h23 := (tr_fold h22 9#5 7#5 7#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 4 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r34 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r34))).pc_eq (pcAt_succ _ 22)
  refine StepReachesExt.ext_step (i := .faddV4S 31#5 11#5 8#5) (Tr.run h23) (fetch_tr h23 (hc 23 (by decide))) (by decide) ?_
  have h24 := (tr_fold h23 31#5 11#5 8#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 5 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r35 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r35))).pc_eq (pcAt_succ _ 23)
  refine StepReachesExt.ext_step (i := .faddV4S 30#5 2#5 2#5) (Tr.run h24) (fetch_tr h24 (hc 24 (by decide))) (by decide) ?_
  have h25 := (tr_fold h24 30#5 2#5 2#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 6 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r36 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r36))).pc_eq (pcAt_succ _ 24)
  refine StepReachesExt.ext_step (i := .faddV4S 10#5 1#5 1#5) (Tr.run h25) (fetch_tr h25 (hc 25 (by decide))) (by decide) ?_
  have h26 := (tr_fold h25 10#5 1#5 1#5 E.x (addVec (addVec l0 a.l1) a.l2) a.l3 7 m2 n3 (by decide)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])
    (by first | exact r37 | (simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r37))).pc_eq (pcAt_succ _ 25)
  bstep h26, hc, 26, (.addSubShift .W64 .SUBS .xzr (.gpr 15#5) (.gpr 19#5) .LSL 0)
  have h27 := (tr_cmpR' h26 15#5 19#5).pc_eq (pcAt_succ _ 26)
  bstep h27, hc, 27, (.bCond .LE 0x19c#64)
  have h28 := tr_bc h27 .LE 0x19c#64
  have hg : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 5#5 → upd (upd s.regs.read 5#5 (s.regs.read 13#5 + s.regs.read 9#5 <<< 0)) 0#5
      (upd s.regs.read 5#5 (s.regs.read 13#5 + s.regs.read 9#5 <<< 0) 8#5) i = s.regs.read i :=
    fun i a b => (upd_ne _ _ a).trans (upd_ne _ _ b)
  have hcond : ConditionHolds .LE (subPState (s.regs.read 15#5) (s.regs.read 19#5)) = decide (E.nT = 0) := by
    rw [hmid.ctl.x15, hmid.ctl.x19, cond_le (by omega) (by omega)]
    exact decide_eq_decide.2 (by omega)
  rw [hg 15#5 (by decide) (by decide), hg 19#5 (by decide) (by decide), hcond] at h28
  have hfl : f ||| (0#32 ||| colF E.x l0 a.l1 0 ||| colF E.x l0 a.l1 1 ||| colF E.x l0 a.l1 2 ||| colF E.x l0 a.l1 3 ||| colF E.x l0 a.l1 4 ||| colF E.x l0 a.l1 5 ||| colF E.x l0 a.l1 6 ||| colF E.x l0 a.l1 7 ||| colF E.x (addVec l0 a.l1) a.l2 3 ||| colF E.x (addVec l0 a.l1) a.l2 0 ||| colF E.x (addVec l0 a.l1) a.l2 5 ||| colF E.x (addVec l0 a.l1) a.l2 7 ||| colF E.x (addVec l0 a.l1) a.l2 1 ||| colF E.x (addVec l0 a.l1) a.l2 2 ||| colF E.x (addVec l0 a.l1) a.l2 4 ||| colF E.x (addVec l0 a.l1) a.l2 6 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 0 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 1 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 2 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 3 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 4 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 5 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 6 ||| colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 7) = f ||| combFlags E.x l0 a := by
    have F : ∀ d s : List SumTree, d.length = 32 → s.length = 32 → addsFlags E.x (addVec d s) =
        colF E.x d s 0 ||| colF E.x d s 1 ||| colF E.x d s 2 ||| colF E.x d s 3 ||| colF E.x d s 4 |||
          colF E.x d s 5 ||| colF E.x d s 6 ||| colF E.x d s 7 := fun d s h1 h2 => by
      have := fold_flags E.x d s 0#32
      simp only [BitVec.zero_or] at this
      rw [← foldFlags_adds E.x d s h1 h2, ← this]; rfl
    rw [combFlags, combine, F _ _ hl n1, F _ _ m1 n2, F _ _ m2 n3, BitVec.zero_or]
    congr 1
    generalize colF E.x l0 a.l1 = A
    generalize colF E.x (addVec l0 a.l1) a.l2 = B
    generalize colF E.x (addVec (addVec l0 a.l1) a.l2) a.l3 = C
    ac_rfl
  by_cases hT : 0 < E.nT
  · have hz : ¬ E.nT = 0 := by omega
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at h28
    have h28 := h28.pc_eq (pcAt_succ _ 27)
    bstep h28, hc, 28, .nop
    have h29 := (tr_nop h28).pc_eq (pcAt_succ _ 28)
    have hM := mid_of_tr hmid h29 (fun i hi => hg i (by revert i; decide) (by revert i; decide))
      fun _ => hg _ (by decide) (by decide)
    rw [hfl] at hM
    refine StepReachesExt.here ⟨keep_of_eq5 h29.mem fun i h1 h2 => (h29.regs i).trans (hg i h1 h2), ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨⟨?_, hM, m3, ?_⟩, hT, ?_, ?_⟩
    · rw [h29.pc]; unfold pcAt Env.pcOf; bv_omega
    · intro k hk _
      rw [h29.vregs]
      interval_cases k <;>
        simp (config := { decide := true }) only [upd, ↓reduceIte] <;> rfl
    · rw [h29.regs, upd_eq]; exact (upd_ne _ _ (by decide)).trans hmid.ctl.x8
    · rw [h29.regs, upd_ne _ _ (by decide), upd_eq, hmid.ctl.x13, hmid.ctl.x9, BitVec.shiftLeft_zero, BitVec.add_comm]
  · have hz : E.nT = 0 := by omega
    simp only [hz, decide_true, ↓reduceIte] at h28
    have hM := mid_of_tr hmid h28 (fun i hi => hg i (by revert i; decide) (by revert i; decide))
      fun _ => hg _ (by decide) (by decide)
    rw [hfl] at hM
    refine StepReachesExt.here ⟨keep_of_eq5 h28.mem fun i h1 h2 => (h28.regs i).trans (hg i h1 h2), ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨?_, hM, m3, ?_⟩
    · rw [h28.pc]; unfold pcAt Env.pcOf; bv_omega
    · intro k hk _
      rw [h28.vregs]
      interval_cases k <;>
        simp (config := { decide := true }) only [upd, ↓reduceIte] <;> rfl

end FPLean.Kernels.SVE128
