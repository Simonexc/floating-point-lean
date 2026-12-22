import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem
import FPLean.Kernels.TorchSum.Proofs.SVE128.KitLoop

/-!
# Phase 2, stream D: `vtLoop` (`0x398–0x3ac`)
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

namespace StreamD

theorem fadd_lanes (A B : Nat → BitVec 32) :
    FPLean.Spikes.VSum.faddV4SResult (lanes4 A) (lanes4 B) = lanes4 (fun l => add32 (A l) (B l)) ∧
    FPLean.Spikes.VSum.faddV4SFlags (lanes4 A) (lanes4 B) =
      (fpAdd fpFormat32 .RNE (A 0) (B 0)).2 ||| (fpAdd fpFormat32 .RNE (A 1) (B 1)).2 |||
        (fpAdd fpFormat32 .RNE (A 2) (B 2)).2 ||| (fpAdd fpFormat32 .RNE (A 3) (B 3)).2 := by
  obtain ⟨a0, a1, a2, a3⟩ := lane32_lanes4 A
  obtain ⟨b0, b1, b2, b3⟩ := lane32_lanes4 B
  refine ⟨?_, ?_⟩
  · simp only [FPLean.Spikes.VSum.faddV4SResult]
    rw [a0, a1, a2, a3, b0, b1, b2, b3]; rfl
  · simp only [FPLean.Spikes.VSum.faddV4SFlags]
    rw [a0, a1, a2, a3, b0, b1, b2, b3]; rfl

/-- `addsFlags` of the first eight columns. -/
theorem adds8 (x : Nat → BitVec 32) (T : List SumTree) (h : T.length = 32) :
    addsFlags x (T.take 8) =
      (topFlag x (T.getD 0 .zero) ||| topFlag x (T.getD 1 .zero) ||| topFlag x (T.getD 2 .zero) |||
        topFlag x (T.getD 3 .zero)) ||| (topFlag x (T.getD 4 .zero) ||| topFlag x (T.getD 5 .zero) |||
        topFlag x (T.getD 6 .zero) ||| topFlag x (T.getD 7 .zero)) := by
  have e : T.take 8 = (List.range 8).map fun c => T.getD c .zero := by
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      have hi : i < T.length := by simp at h1; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [e]
  simp only [addsFlags, List.range, List.range.loop, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    BitVec.zero_or, BitVec.or_assoc]

/-! ## One step of the vector tail -/

theorem step_eq (ps : List SumTree) (i : Nat) : vecTail .neonWheel ps i 1 = addPrefix ps 8 (i * 4) := rfl

theorem step_len (ps : List SumTree) (i : Nat) (h : ps.length = 32) :
    (vecTail .neonWheel ps i 1).length = 32 := by
  rw [vecTail_len _ _ _ (by omega), h]

theorem step_lt (ps : List SumTree) (i c : Nat) (h : ps.length = 32) (hc : c < 8) :
    (vecTail .neonWheel ps i 1).getD c .zero = .add (ps.getD c .zero) (.leaf (4 * i + c)) := by
  have h1 : c < ps.length := by omega
  rw [step_eq, addPrefix, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [addVec]; omega),
    addVec, List.getElem?_zipWith, List.getElem?_take_of_lt hc, List.getElem?_map, List.getElem?_range hc,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Nat.mul_comm i 4]
  rfl

theorem step_ge (ps : List SumTree) (i c : Nat) (h : ps.length = 32) (hc : 8 ≤ c) :
    (vecTail .neonWheel ps i 1).getD c .zero = ps.getD c .zero := by
  have hl : (addVec (ps.take 8) ((List.range 8).map fun c => SumTree.leaf (i * 4 + c))).length = 8 := by
    simp [addVec]; omega
  rw [step_eq, addPrefix, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
    List.getElem?_drop, List.getD_eq_getElem?_getD, show 8 + (c - 8) = c by omega]

theorem step_acc_ge (x : Nat → BitVec 32) (ps : List SumTree) (i k : Nat) (h : ps.length = 32) (hk : 2 ≤ k) :
    accV x (vecTail .neonWheel ps i 1) k = accV x ps k := by
  unfold accV lanes4
  simp only [step_ge ps i _ h (show 8 ≤ 4 * k + 0 by omega), step_ge ps i _ h (show 8 ≤ 4 * k + 1 by omega),
    step_ge ps i _ h (show 8 ≤ 4 * k + 2 by omega), step_ge ps i _ h (show 8 ≤ 4 * k + 3 by omega)]

/-- Input vector `e` (elements `4 e … 4 e + 3`). -/
def vecV (x : Nat → BitVec 32) (e : Nat) : BitVec 128 := lanes4 fun l => x (4 * e + l)

theorem step_fadd (x : Nat → BitVec 32) (ps : List SumTree) (i k : Nat) (h : ps.length = 32) (hk : k < 2) :
    FPLean.Spikes.VSum.faddV4SResult (accV x ps k) (vecV x (i + k)) = accV x (vecTail .neonWheel ps i 1) k ∧
    FPLean.Spikes.VSum.faddV4SFlags (accV x ps k) (vecV x (i + k)) =
      topFlag x ((vecTail .neonWheel ps i 1).getD (4 * k) .zero) |||
      topFlag x ((vecTail .neonWheel ps i 1).getD (4 * k + 1) .zero) |||
      topFlag x ((vecTail .neonWheel ps i 1).getD (4 * k + 2) .zero) |||
      topFlag x ((vecTail .neonWheel ps i 1).getD (4 * k + 3) .zero) := by
  obtain ⟨e1, e2⟩ := fadd_lanes (fun l => (ps.getD (4 * k + l) .zero).eval x) (fun l => x (4 * (i + k) + l))
  have q : ∀ l, 4 * (i + k) + l = 4 * i + (4 * k + l) := fun l => by omega
  unfold accV vecV
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · unfold lanes4
    simp only [step_lt ps i _ h (show 4 * k + 0 < 8 by omega), step_lt ps i _ h (show 4 * k + 1 < 8 by omega),
      step_lt ps i _ h (show 4 * k + 2 < 8 by omega), step_lt ps i _ h (show 4 * k + 3 < 8 by omega),
      SumTree.eval, q]
  · simp only [step_lt ps i _ h (show 4 * k < 8 by omega), step_lt ps i _ h (show 4 * k + 1 < 8 by omega),
      step_lt ps i _ h (show 4 * k + 2 < 8 by omega), step_lt ps i _ h (show 4 * k + 3 < 8 by omega),
      topFlag, SumTree.eval, q, Nat.add_zero]

/-! ## Input vectors -/

theorem lanes22_eq (f : Nat → BitVec 32) : lanes22 f = lanes4 f := by
  unfold lanes22 lanes4
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Vector `e` of the input is readable and holds `vecV`. -/
theorem vecData {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m) (e : Nat)
    (he : 4 * e + 4 ≤ E.n) :
    m.canRead (E.inP + BitVec.ofNat 64 (16 * e)) 16 = true ∧
      m.read128 (E.inP + BitVec.ofNat 64 (16 * e)) = vecV E.x e := by
  have hbytes : ∀ i (hi : i < (FPLean.Spikes.Sum.floatBytes E.xs).length),
      (m.perm (E.inP + BitVec.ofNat 64 i)).r = true ∧ m.isLazyFree (E.inP + BitVec.ofNat 64 i) = false ∧
      m.read8 (E.inP + BitVec.ofNat 64 i) = (FPLean.Spikes.Sum.floatBytes E.xs)[i] := by
    intro i hi
    have hl : (FPLean.Spikes.Sum.floatBytes E.xs).length = 4 * E.n :=
      FPLean.Spikes.Sum.floatBytes_length E.xs
    obtain ⟨p, mr, v⟩ := hm.input i (by omega)
    refine ⟨p, isLazyFree_of_meta mr, ?_⟩
    rw [v]
    have hi' : i < (List.flatMap leBytes32 E.xs).length := hi
    simp only [V2.floatBytes, FPLean.Spikes.Sum.floatBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  have hw : ∀ l, l < 4 → m.canRead (E.inP + BitVec.ofNat 64 (16 * e) + BitVec.ofNat 64 (4 * l)) 4 = true ∧
      m.read32 (E.inP + BitVec.ofNat 64 (16 * e) + BitVec.ofNat 64 (4 * l)) = E.x (4 * e + l) := by
    intro l hl
    have hi : 4 * e + l < E.xs.length := by unfold Env.n at he; omega
    obtain ⟨c, v⟩ := tailData_of_bytes hbytes _ hi
    rw [BitVec.add_assoc, ofNat_add, show 16 * e + 4 * l = 4 * (4 * e + l) by omega]
    refine ⟨c, v.trans ?_⟩
    show _ = E.xs.getD _ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  obtain ⟨c0, v0⟩ := hw 0 (by omega)
  obtain ⟨c1, v1⟩ := hw 1 (by omega)
  obtain ⟨c2, v2⟩ := hw 2 (by omega)
  obtain ⟨c3, v3⟩ := hw 3 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at c0 v0
  refine ⟨canRead_16 m _ c0 c1 c2 c3, ?_⟩
  rw [read128_eq, vecV, ← lanes22_eq, lanes22]
  have e4 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 1) = a + 4#64 := fun _ => rfl
  have e8 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 2) = a + 8#64 := fun _ => rfl
  have e12 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 3) = a + 12#64 := fun _ => rfl
  rw [e4] at v1; rw [e8] at v2; rw [e12] at v3
  rw [v0, v1, v2, v3]

/-! ## The loop -/

/-- State after `cnt` steps from vector `i`. -/
structure VtPost (s : State) (pc p : BitVec 64) (x : Nat → BitVec 32) (ps : List SumTree) (i cnt : Nat)
    (u : State) : Prop where
  run : u.status = .Running
  pc : u.pc = pc
  mem : u.mem = s.mem
  sp : u.sp = s.sp
  vl : u.sve.vlLen = s.sve.vlLen
  x0 : u.regs.read 0#5 = p + BitVec.ofNat 64 (16 * (i + 2 * cnt))
  regs : ∀ r, r ≠ 0#5 → u.regs.read r = s.regs.read r
  vregs : ∀ k, k < 8 → u.vregs.read (psReg k) = accV x (vecTail .neonWheel ps i cnt) k
  fpsr : u.fpsr = s.fpsr ||| vtFlags x ps i cnt

/-- One iteration. -/
theorem vtIter (base p : BitVec 64) (x : Nat → BitVec 32) (s : State) (ps : List SumTree) (i : Nat)
    (hl : ps.length = 32) (hrun : s.status = .Running) (hpc : s.pc = base)
    (hc : ∀ k, k < 6 → fetchWord s.mem (pcAt base k) = some (vtLoopWords.getD k 0#32))
    (hx0 : s.regs.read 0#5 = p + BitVec.ofNat 64 (16 * i))
    (hv : ∀ k, k < 8 → s.vregs.read (psReg k) = accV x ps k)
    (hd : ∀ k, k < 2 → s.mem.canRead (p + BitVec.ofNat 64 (16 * (i + k))) 16 = true ∧
      s.mem.read128 (p + BitVec.ofNat 64 (16 * (i + k))) = vecV x (i + k)) :
    StepReachesExt Program.pureMem (VtPost s
      (if p + BitVec.ofNat 64 (16 * (i + 2)) = s.regs.read 5#5 then pcAt base 6 else base) p x ps i 1) s := by
  have h0 : Tr s s (pcAt base 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hrun).pc_eq (by rw [hpc]; simp [pcAt])
  have a0 : s.regs.read 0#5 + 0#64 = p + BitVec.ofNat 64 (16 * (i + 0)) := by rw [hx0, BitVec.add_zero, Nat.add_zero]
  have a1 : p + BitVec.ofNat 64 (16 * (i + 0)) + 16#64 = p + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add]; congr 2
  have a2 : s.regs.read 0#5 + (0x020#12).zeroExtend 64 = p + BitVec.ofNat 64 (16 * (i + 2)) := by
    rw [hx0, BitVec.add_assoc, show ((0x020#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ofNat_add]
    congr 2
  obtain ⟨c0, v0⟩ := hd 0 (by decide)
  obtain ⟨c1, v1⟩ := hd 1 (by decide)
  obtain ⟨e0, g0⟩ := step_fadd x ps i 0 hl (by decide)
  obtain ⟨e1, g1⟩ := step_fadd x ps i 1 hl (by decide)
  have r0 : s.vregs.read 0#5 = accV x ps 0 := hv 0 (by decide)
  have r1 : s.vregs.read 3#5 = accV x ps 1 := hv 1 (by decide)
  bstep h0, hc, 0, (iLdp 9#5 4#5 0#64)
  have h1 := (tr_ldp h0 9#5 4#5 0#64 (by rw [a0]; exact c0) (by rw [a0, a1]; exact c1)).pc_eq (pcAt_succ base 0)
  rw [a0, a1, v0, v1] at h1
  bstep h1, hc, 1, (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x020#12 false)
  have h2 := (tr_addI h1 0#5 0#5 0x020#12).pc_eq (pcAt_succ base 1)
  rw [a2] at h2
  refine StepReachesExt.ext_step (i := .faddV4S 9#5 0#5 0#5) (Tr.run h2) (fetch_tr h2 (hc 2 (by decide))) (by decide) ?_
  have h3 := (tr_faddV h2 9#5 0#5 0#5 (a := accV x ps 0) (b := vecV x (i + 0))
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r0)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])).pc_eq (pcAt_succ base 2)
  rw [e0, g0] at h3
  refine StepReachesExt.ext_step (i := .faddV4S 4#5 3#5 3#5) (Tr.run h3) (fetch_tr h3 (hc 3 (by decide))) (by decide) ?_
  have h4 := (tr_faddV h3 4#5 3#5 3#5 (a := accV x ps 1) (b := vecV x (i + 1))
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r1)
    (by simp (config := { decide := true }) only [upd, ↓reduceIte])).pc_eq (pcAt_succ base 3)
  rw [e1, g1] at h4
  bstep h4, hc, 4, (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 5#5) .LSL 0)
  have h5 := (tr_cmpR' h4 0#5 5#5).pc_eq (pcAt_succ base 4)
  rw [upd_eq, upd_ne _ _ (by decide)] at h5
  bstep h5, hc, 5, (.bCond .NE 0xffffffffffffffec#64)
  have h6 := tr_bc h5 .NE 0xffffffffffffffec#64
  rw [conditionHolds_NE_subPState] at h6
  refine StepReachesExt.here ⟨h6.run, ?_, h6.mem, h6.sp, h6.vl, ?_, ?_, ?_, ?_⟩
  · rw [h6.pc]
    by_cases he : p + BitVec.ofNat 64 (16 * (i + 2)) = s.regs.read 5#5
    · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact pcAt_succ base 5
    · rw [ite_eq_left (by rw [bne_iff_ne]; exact he), ite_eq_right he]
      unfold pcAt; bv_omega
  · rw [h6.regs, upd_eq]
  · intro r hr; rw [h6.regs, upd_ne _ _ hr]
  · intro k hk
    rw [h6.vregs]
    have hh := hv k hk
    have hge := step_acc_ge x ps i k hl
    interval_cases k
    · simp (config := { decide := true }) only [upd, ↓reduceIte]
    · simp (config := { decide := true }) only [upd, ↓reduceIte]
    all_goals
      rw [hge (by decide), ← hh]
      simp (config := { decide := true }) only [upd, ↓reduceIte]
  · rw [h6.fpsr, vtFlags, vtFlags, BitVec.or_zero, adds8 x _ (step_len ps i hl), BitVec.zero_or]

/-- `cnt ≥ 1` iterations. -/
theorem vtLoopG (base p : BitVec 64) (x : Nat → BitVec 32) :
    ∀ (cnt : Nat) (s : State) (ps : List SumTree) (i : Nat), 0 < cnt → 32 * cnt < 2 ^ 64 → ps.length = 32 →
      s.status = .Running → s.pc = base →
      (∀ k, k < 6 → fetchWord s.mem (pcAt base k) = some (vtLoopWords.getD k 0#32)) →
      s.regs.read 0#5 = p + BitVec.ofNat 64 (16 * i) →
      s.regs.read 5#5 = p + BitVec.ofNat 64 (16 * (i + 2 * cnt)) →
      (∀ k, k < 8 → s.vregs.read (psReg k) = accV x ps k) →
      (∀ k, k < 2 * cnt → s.mem.canRead (p + BitVec.ofNat 64 (16 * (i + k))) 16 = true ∧
        s.mem.read128 (p + BitVec.ofNat 64 (16 * (i + k))) = vecV x (i + k)) →
      StepReachesExt Program.pureMem (VtPost s (pcAt base 6) p x ps i cnt) s := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ h; omega
  | succ cnt ih =>
    intro s ps i _ hb hl hrun hpc hc hx0 hx5 hv hd
    refine StepReachesExt.trans (vtIter base p x s ps i hl hrun hpc hc hx0 hv fun k hk => hd k (by omega))
      fun u hu => ?_
    by_cases h0 : cnt = 0
    · subst h0
      refine StepReachesExt.here ⟨hu.run, ?_, hu.mem, hu.sp, hu.vl, hu.x0, hu.regs, hu.vregs, hu.fpsr⟩
      rw [hu.pc, ite_eq_left (by rw [hx5])]
    · have hne : p + BitVec.ofNat 64 (16 * (i + 2)) ≠ s.regs.read 5#5 := by
        rw [hx5, show 16 * (i + 2 * (cnt + 1)) = 16 * (i + 2) + 32 * cnt by omega, ← ofNat_add, ← BitVec.add_assoc]
        intro h
        have h1 : (BitVec.ofNat 64 (32 * cnt)).toNat = 32 * cnt := toNat64 (by omega)
        generalize p + BitVec.ofNat 64 (16 * (i + 2)) = P at h
        generalize BitVec.ofNat 64 (32 * cnt) = C at h h1
        bv_omega
      have hk := ih u (vecTail .neonWheel ps i 1) (i + 2) (by omega) (by omega) (step_len ps i hl) hu.run
        (by rw [hu.pc, ite_eq_right hne]) (by rw [hu.mem]; exact hc) hu.x0
        (by rw [hu.regs _ (by decide), hx5]; congr 2; omega) hu.vregs
        (fun k hk => by rw [hu.mem, show i + 2 + k = i + (k + 2) by omega]; exact hd (k + 2) (by omega))
      refine StepReachesExt.trans hk fun v hw => StepReachesExt.here ⟨hw.run, hw.pc, hw.mem.trans hu.mem,
        hw.sp.trans hu.sp, hw.vl.trans hu.vl, ?_, fun r hr => (hw.regs r hr).trans (hu.regs r hr), hw.vregs, ?_⟩
      · rw [hw.x0]; congr 2; omega
      · rw [hw.fpsr, hu.fpsr, BitVec.or_assoc]
        simp only [vtFlags, BitVec.or_zero]

end StreamD

open StreamD

/-- `0x398–0x3ac`: the 2-vector loop, `nT` steps. -/
theorem vtLoop_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x398 vtLoopWords) :
    ∀ E ps f, Region code E false (CutVt E ps f)
      (CutPs E 0x3b0 (vecTail .neonWheel ps (8 * E.m) E.nT) (f ||| vtFlags E.x ps (8 * E.m) E.nT)) := by
  intro E ps f s hval _ hm hs
  obtain ⟨⟨hpc, hmid, hlen, hv⟩, hT, hx0, hx5⟩ := hs
  obtain ⟨d, hd8, hq, hnT⟩ := q_split E
  have hq4 : 4 * E.q ≤ E.n := by unfold Env.q; omega
  refine StepReachesExt.trans (vtLoopG (E.pcOf 0x398) E.inP E.x E.nT s ps (8 * E.m) hT (by omega) hlen hmid.run hpc
    (fetch_of_codeHas hm hcw (by decide)) (by rw [hx0]; congr 2; omega)
    (by rw [hx5, x13v_eq E hT]; congr 2; omega) (fun k hk => hv k hk (by simp))
    (fun k hk => vecData hm _ (by omega))) fun t ht => ?_
  refine StepReachesExt.here ⟨keep_of_eq ht.mem ht.regs, ?_, ⟨ht.run, ht.sp.trans hmid.sp, ht.vl.trans hmid.vl,
    by rw [ht.fpsr, hmid.fpsr, BitVec.or_assoc], ctl_congr hmid.ctl fun i hi => ht.regs i (by revert i; decide),
    slots_congr ht.mem hmid.slots, fun h => (ht.regs _ (by decide)).trans (hmid.x21 h)⟩, ?_,
    fun k hk _ => ht.vregs k hk⟩
  · rw [ht.pc]; unfold pcAt Env.pcOf; bv_omega
  · rw [vecTail_len _ _ _ (by omega), hlen]

end FPLean.Kernels.SVE128
