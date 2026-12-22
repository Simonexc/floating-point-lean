-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.OuterKit
import Mathlib.Tactic.IntervalCases

/-!
# Integration skeleton, item 3 (stretch): the outer block iteration (untrusted, proved)

The three `RegionFacts` fields of the block loop that no spike covered, proved from the instruction
semantics (each from one extra hypothesis: the region's code words, `CodeHasWords`):
* `count_field`: `0x280–0x28c` (`blkCount`: `x6 += 2^lp`, `x5 += 128·2^lp`, `cmp x7, x6`, `b.ge`);
* `reload_field`: `0x1c4–0x1cc` (`reload`: `ldp` of the four spilled registers, `x0 = x6`);
* `entry_field`: `0x150–0x17c` (`blkEntry`: L0 zeroed, `x0` to the block, the two `stp` spills
  to the frame at `0x158`/`0x15c`, i.e. absolute `0x33dc508`/`0x33dc50c`).

With `Shape.body_field` and `Shape.prom_field`, `outer_iter` composes one whole iteration
`0x150 → 0x28c` (absolute `0x33dc500 → 0x33dc63c`): from `CutBlk b` to `CutBlk (b+1)` or `CutBlkDone
(b+1)`, with the promoted levels and the OR of the body and promotion flags.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail

/-! ## Code words of the three regions -/

def countWords : List (BitVec 32) := [0x8b060146#32, 0x8b1500a5#32, 0xeb0600ff#32, 0x54fff62a#32]
def reloadWords : List (BitVec 32) := [0xad43dbeb#32, 0xaa0603e0#32, 0xad44abf5#32]
def entryWords : List (BitVec 32) :=
  [0x4f000400#32, 0x8b001d20#32, 0xad03dbeb#32, 0xad04abf5#32, 0x4ea01c07#32, 0x4ea01c06#32,
    0x4ea01c05#32, 0x4ea01c04#32, 0x4ea01c03#32, 0x4ea01c02#32, 0x4ea01c01#32, 0xd503201f#32]

/-! ## Small facts -/

theorem upd_ne {α : Type} (f : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd f i v j = f j := by simp [upd, h]

theorem upd_eq {α : Type} (f : BitVec 5 → α) (i : BitVec 5) (v : α) : upd f i v i = v := by
  simp [upd]

theorem fetch_tr {s0 t : State} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} {k : Nat} {w : BitVec 32}
    (h : Tr s0 t (pcAt base k) gr vr fl ps) (hc : fetchWord s0.mem (pcAt base k) = some w) :
    fetchWord t.mem t.pc = some w := by
  rw [h.mem, h.pc]; exact hc

theorem keep_of_tr {E : Env} {s t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} (h : Tr s t pc gr vr fl ps)
    (hr : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → gr i = s.regs.read i) : Keep E false s t where
  perm a := by rw [h.mem]
  mread a := by rw [h.mem]
  lazy a := by rw [h.mem]
  bytes a _ _ := by rw [h.mem]
  hi i h1 h2 := (h.regs i).trans (hr i h1 h2)

theorem spAligned_of {s : State} {E : Env} (hsp : s.sp = E.spF) (h : E.spF.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold CpuState.spAligned
  rw [hsp, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0b1111#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add_ofNat]

theorem sle_ofNat {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    BitVec.sle (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  rw [BitVec.sle_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  have h1 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have h2 : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (by omega)
  have c1 : 2 * x < 2 ^ 64 := by omega
  have c2 : 2 * y < 2 ^ 64 := by omega
  simp only [h1, h2, c1, c2, ↓reduceIte]
  simp

/-! ## `blkCount` (`0x280–0x28c`) -/

theorem dc0 : decode (countWords.getD 0 0#32) =
    some (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 10#5) (.gpr 6#5) .LSL 0) := rfl
theorem dc1 : decode (countWords.getD 1 0#32) =
    some (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 21#5) .LSL 0) := rfl
theorem dc2 : decode (countWords.getD 2 0#32) =
    some (.addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 6#5) .LSL 0) := rfl
theorem dc3 : decode (countWords.getD 3 0#32) = some (.bCond .GE 0xfffffffffffffec4#64) := rfl
theorem xc0 : decodeExt (countWords.getD 0 0#32) = none := by decide
theorem xc1 : decodeExt (countWords.getD 1 0#32) = none := by decide
theorem xc2 : decodeExt (countWords.getD 2 0#32) = none := by decide
theorem xc3 : decodeExt (countWords.getD 3 0#32) = none := by decide

theorem count_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x280 countWords) :
    ∀ E b a f, Region code E false (CutCount E b a f) fun t =>
      if (b + 2) * E.S ≤ E.m then CutBlk E (b + 1) a f t else CutBlkDone E (b + 1) a f t := by
  intro E b a f s hv _ hm hs
  obtain ⟨hpc, hmid, hblk, hx0, hlv, hb, hl1, hl2, hl3⟩ := hs
  have hm56 := m_lt E hv
  have hS : 0 < E.S := by unfold Env.S; exact Nat.two_pow_pos _
  have hSm : E.S ≤ E.m := by
    have : 1 * E.S ≤ (b + 1) * E.S := Nat.mul_le_mul_right _ (by omega)
    omega
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x280) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) dc0 xc0 (by intro h; cases h) ?_
  have h1 := (tr_addR h0 6#5 10#5 6#5 0 (by decide) (by decide) (h0.regs 10#5) (h0.regs 6#5)).pc_eq
    (pcAt_succ _ 0)
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) dc1 xc1 (by intro h; cases h) ?_
  have h2 := (tr_addR h1 5#5 5#5 21#5 0 (by decide) (by decide) (h1.regs 5#5) (h1.regs 21#5)).pc_eq
    (pcAt_succ _ 1)
  refine reach_base h2.run (fetch_tr h2 (hc 2 (by decide))) dc2 xc2 (by intro h; cases h) ?_
  have h3 := (tr_cmpR h2 7#5 6#5 (h2.regs 7#5) (h2.regs 6#5)).pc_eq (pcAt_succ _ 2)
  refine reach_base h3.run (fetch_tr h3 (hc 3 (by decide))) dc3 xc3 (by intro h; cases h) ?_
  have h4 := tr_bge 0xfffffffffffffec4#64 h3
  rw [upd_ne s.regs.read _ (show (5#5 : BitVec 5) ≠ 6#5 by decide),
    upd_ne s.regs.read _ (show (21#5 : BitVec 5) ≠ 6#5 by decide)] at h4
  -- register values
  have e6 : s.regs.read 10#5 + s.regs.read 6#5 <<< 0 = BitVec.ofNat 64 ((b + 1 + 1) * E.S) := by
    rw [hblk.x10, hblk.x6, BitVec.shiftLeft_zero, ofNat_add]; congr 1; ring
  have e5 : s.regs.read 5#5 + s.regs.read 21#5 <<< 0 =
      E.inP + BitVec.ofNat 64 (128 * ((b + 1 + 1) * E.S)) := by
    rw [hblk.x5, hblk.x21, BitVec.shiftLeft_zero, BitVec.add_assoc, ofNat_add]; congr 2; ring
  set g := upd (upd s.regs.read 6#5 (s.regs.read 10#5 + s.regs.read 6#5 <<< 0)) 5#5
    (s.regs.read 5#5 + s.regs.read 21#5 <<< 0) with hg
  have gk : ∀ i : BitVec 5, i ≠ 5#5 → i ≠ 6#5 → g i = s.regs.read i := fun i h5 h6 => by
    rw [hg, upd_ne _ _ h5, upd_ne _ _ h6]
  have g5 : g 5#5 = E.inP + BitVec.ofNat 64 (128 * ((b + 1 + 1) * E.S)) := by rw [hg, upd_eq, e5]
  have g6 : g 6#5 = BitVec.ofNat 64 ((b + 1 + 1) * E.S) := by
    rw [hg, upd_ne _ _ (by decide), upd_eq, e6]
  have hge : ConditionHolds .GE (AtomSep.subPState (g 7#5) (g 6#5)) = decide ((b + 2) * E.S ≤ E.m) := by
    have hb2 : (b + 1 + 1) * E.S ≤ 2 * E.m := by rw [Nat.add_mul, one_mul]; omega
    rw [gk _ (by decide) (by decide), g6, hmid.ctl.x7, AtomSep.conditionHolds_GE_subPState,
      sle_ofNat (by omega) (by omega)]
  rw [hge] at h4
  have hkeep : Keep E false s _ := keep_of_tr h4 fun i h1 _ =>
    gk i (by rintro rfl; exact absurd h1 (by decide)) (by rintro rfl; exact absurd h1 (by decide))
  have hmid' : Mid E true f _ := ⟨h4.run, h4.sp.trans hmid.sp, h4.vl.trans hmid.vl,
    by rw [h4.fpsr, BitVec.or_zero, hmid.fpsr],
    ctl_congr hmid.ctl fun i hi => (h4.regs i).trans (gk i (by revert i; decide) (by revert i; decide)),
    slots_congr h4.mem hmid.slots, fun h => absurd h (by decide)⟩
  have hblk' : BlkCtl E (b + 1) _ := ⟨(h4.regs 5#5).trans g5, (h4.regs 6#5).trans g6,
    (h4.regs 10#5).trans ((gk _ (by decide) (by decide)).trans hblk.x10),
    (h4.regs 11#5).trans ((gk _ (by decide) (by decide)).trans hblk.x11),
    (h4.regs 20#5).trans ((gk _ (by decide) (by decide)).trans hblk.x20),
    (h4.regs 21#5).trans ((gk _ (by decide) (by decide)).trans hblk.x21)⟩
  have hx0' := (h4.regs 0#5).trans ((gk _ (by decide) (by decide)).trans hx0)
  by_cases hc2 : (b + 2) * E.S ≤ E.m
  · simp only [hc2, decide_true, ↓reduceIte] at h4 ⊢
    refine StepReachesExt.here ⟨hkeep, ?_, hmid', hblk', hx0', hlv, hc2,
      fun k hk hs => (h4.vregs _).trans (hl1 k hk hs), fun k hk hs => (h4.vregs _).trans (hl2 k hk hs),
      fun k hk hs => (h4.vregs _).trans (hl3 k hk hs)⟩
    rw [h4.pc]; unfold pcAt Env.pcOf; bv_omega
  · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
    refine StepReachesExt.here ⟨hkeep, ?_, hmid', hx0', hlv, hb, Nat.lt_of_not_le hc2,
      fun k hk hs => (h4.vregs _).trans (hl1 k hk hs), fun k hk hs => (h4.vregs _).trans (hl2 k hk hs),
      fun k hk hs => (h4.vregs _).trans (hl3 k hk hs)⟩
    rw [h4.pc]; unfold pcAt Env.pcOf; bv_omega

/-! ## `reload` (`0x1c4–0x1cc`) -/

theorem dr0 : decode (reloadWords.getD 0 0#32) =
    some (.ldpSimd .Q128 11#5 22#5 (.Offset .sp 0x70#64)) := rfl
theorem dr1 : decode (reloadWords.getD 1 0#32) =
    some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 6#5) .LSL 0) := rfl
theorem dr2 : decode (reloadWords.getD 2 0#32) =
    some (.ldpSimd .Q128 21#5 10#5 (.Offset .sp 0x90#64)) := rfl
theorem xr0 : decodeExt (reloadWords.getD 0 0#32) = none := by decide
theorem xr1 : decodeExt (reloadWords.getD 1 0#32) = none := by decide
theorem xr2 : decodeExt (reloadWords.getD 2 0#32) = none := by decide

theorem spF_add (E : Env) (a b : BitVec 64) : E.spF + a + b = E.spF + (a + b) := BitVec.add_assoc _ _ _

theorem reload_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x1c4 reloadWords) :
    ∀ E b a f, Region code E false (CutReload E b a f) (CutProm E b a f) := by
  intro E b a f s hv _ hm hs
  obtain ⟨hpc, hmid, hblk, hx0, hlv, hb, hsp, hl0, hl1, hl2, hl3⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hmid.sp hm.spAl
  have h0 : Tr s s (pcAt (E.pcOf 0x1c4) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) dr0 xr0 (by intro h; cases h) ?_
  have h1 := (tr_ldpSP h0 11#5 22#5 0x70#64 hal
    (by rw [hmid.sp]; exact frame_canRead hm 0x70 (by decide))
    (by rw [hmid.sp, spF_add]; exact frame_canRead hm 0x80 (by decide))).pc_eq (pcAt_succ _ 0)
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) dr1 xr1 (by intro h; cases h) ?_
  have h2 := (tr_movR h1 0#5 6#5 (by decide) (h1.regs 6#5)).pc_eq (pcAt_succ _ 1)
  refine reach_base h2.run (fetch_tr h2 (hc 2 (by decide))) dr2 xr2 (by intro h; cases h) ?_
  have h3 := (tr_ldpSP h2 21#5 10#5 0x90#64 hal
    (by rw [hmid.sp]; exact frame_canRead hm 0x90 (by decide))
    (by rw [hmid.sp, spF_add]; exact frame_canRead hm 0xa0 (by decide))).pc_eq (pcAt_succ _ 2)
  simp only [hmid.sp, spF_add, BitVec.reduceAdd] at h3
  obtain ⟨sp1, sp2, sp3, sp4⟩ := hsp
  have gk : ∀ i : BitVec 5, i ≠ 0#5 → upd s.regs.read 0#5 (s.regs.read 6#5) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  have hkeep : Keep E false s _ := keep_of_tr h3 fun i h1 _ =>
    gk i (by rintro rfl; exact absurd h1 (by decide))
  refine StepReachesExt.here ⟨hkeep, ?_, ⟨h3.run, h3.sp.trans hmid.sp, h3.vl.trans hmid.vl,
    by rw [h3.fpsr, BitVec.or_zero, hmid.fpsr],
    ctl_congr hmid.ctl fun i hi => (h3.regs i).trans (gk i (by revert i; decide)),
    slots_congr h3.mem hmid.slots, fun h => absurd h (by decide)⟩,
    ⟨(h3.regs _).trans ((gk _ (by decide)).trans hblk.x5), (h3.regs _).trans ((gk _ (by decide)).trans hblk.x6),
      (h3.regs _).trans ((gk _ (by decide)).trans hblk.x10), (h3.regs _).trans ((gk _ (by decide)).trans hblk.x11),
      (h3.regs _).trans ((gk _ (by decide)).trans hblk.x20), (h3.regs _).trans ((gk _ (by decide)).trans hblk.x21)⟩,
    by rw [h3.regs, upd_eq, hblk.x6], hlv, hb, ?_, ?_, ?_, ?_⟩
  · rw [h3.pc]; unfold pcAt Env.pcOf; bv_omega
  · intro k hk
    rw [h3.vregs, ← hl0 k hk]
    interval_cases k <;> simp [upd, accReg]
  · intro k hk hs
    rw [h3.vregs, ← hl1 k hk hs]
    interval_cases k <;> simp [upd, l1Reg]
  · intro k hk _
    rw [h3.vregs]
    interval_cases k
    · simpa [upd, l2Reg] using hl2 0 (by decide) (by decide)
    · simpa [upd, l2Reg] using hl2 1 (by decide) (by decide)
    · simpa [upd, l2Reg] using sp3
    · simpa [upd, l2Reg] using sp1
    · simpa [upd, l2Reg] using hl2 4 (by decide) (by decide)
    · simpa [upd, l2Reg] using hl2 5 (by decide) (by decide)
    · simpa [upd, l2Reg] using sp2
    · simpa [upd, l2Reg] using hl2 7 (by decide) (by decide)
  · intro k hk _
    rw [h3.vregs]
    interval_cases k
    · simpa [upd, l3Reg] using hl3 0 (by decide) (by decide)
    · simpa [upd, l3Reg] using sp4
    · simpa [upd, l3Reg] using hl3 2 (by decide) (by decide)
    · simpa [upd, l3Reg] using hl3 3 (by decide) (by decide)
    · simpa [upd, l3Reg] using hl3 4 (by decide) (by decide)
    · simpa [upd, l3Reg] using hl3 5 (by decide) (by decide)
    · simpa [upd, l3Reg] using hl3 6 (by decide) (by decide)
    · simpa [upd, l3Reg] using hl3 7 (by decide) (by decide)

/-! ## Stores into the frame -/

/-- `m'` differs from `m` only in frame bytes, which it leaves not `MADV_FREE`; permissions kept. -/
structure FrameOnly (E : Env) (m m' : Memory) : Prop where
  perm : ∀ a, m'.perm a = m.perm a
  out : ∀ a, ¬ E.frame a → m'.cells a = m.cells a
  lazy : ∀ a, E.frame a → m.isLazyFree a = false → m'.isLazyFree a = false

theorem frameOnly_refl (E : Env) (m : Memory) : FrameOnly E m m :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem frameOnly_trans {E : Env} {m1 m2 m3 : Memory} (h1 : FrameOnly E m1 m2) (h2 : FrameOnly E m2 m3) :
    FrameOnly E m1 m3 :=
  ⟨fun a => (h2.perm a).trans (h1.perm a), fun a h => (h2.out a h).trans (h1.out a h),
    fun a h l => h2.lazy a h (h1.lazy a h l)⟩

theorem near_frame (E : Env) {a : BitVec 64} {j : Nat} (hj : j + 16 ≤ 176)
    (h : (a - (E.spF + BitVec.ofNat 64 j)).toNat < 16) : E.frame a := by
  show (a - E.spF).toNat < 176
  have hj' : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem frameOnly_w128 (E : Env) (m : Memory) (j : Nat) (hj : j + 16 ≤ 176) (v : BitVec 128) :
    FrameOnly E m (m.write128 (E.spF + BitVec.ofNat 64 j) v) where
  perm a := w128_perm _ _ _ _
  out a h := w128_out v fun h' => h (near_frame E hj h')
  lazy a _ l := by
    have := w128_point m (E.spF + BitVec.ofNat 64 j) v a
    split at this
    · exact this.2
    · rw [Mem.isLazyFree, this]; exact l

theorem keep_of_frameOnly {code : List (BitVec 8)} {E : Env} {s t : State} (hm : MemOK code E s.mem)
    (hf : FrameOnly E s.mem t.mem)
    (hr : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → t.regs.read i = s.regs.read i) :
    Keep E false s t where
  perm := hf.perm
  mread a := by
    by_cases ha : E.frame a
    · rw [metaReadable_eq, hf.lazy a ha (isLazyFree_of_meta (hm.frameRW a ha).2), (hm.frameRW a ha).2]
      rfl
    · simp only [Mem.metaReadable, hf.out a ha]
  lazy a := by
    by_cases ha : E.frame a
    · rw [hf.lazy a ha (isLazyFree_of_meta (hm.frameRW a ha).2),
        isLazyFree_of_meta (hm.frameRW a ha).2]
    · simp only [Mem.isLazyFree, hf.out a ha]
  bytes a ha _ := read8_of_cells (hf.out a ha)
  hi := hr

theorem codeAt_frameOnly {code : List (BitVec 8)} {E : Env} {m m' : Memory} (hm : MemOK code E m)
    (hf : FrameOnly E m m') : V2.VisCodeAt code E.entry m' := by
  intro i hi
  obtain ⟨p, l, v⟩ := hm.codeAt i hi
  have hnf : ¬ E.frame (E.entry + BitVec.ofNat 64 i) := fun hx => by
    have := (hm.frameRW _ hx).1
    rw [p] at this; cases this
  refine ⟨(hf.perm _).trans p, ?_, (read8_of_cells (hf.out _ hnf)).trans v⟩
  simp only [Mem.isLazyFree, hf.out _ hnf]
  exact l

theorem fetch_of_codeAt' {code : List (BitVec 8)} {E : Env} {m0 m : Memory} (hm : MemOK code E m0)
    (hca : V2.VisCodeAt code E.entry m)
    {off : Nat} {ws : List (BitVec 32)} (hc : CodeHasWords code off ws) (h4 : off % 4 = 0) (k : Nat)
    (hk : k < ws.length) : fetchWord m (pcAt (E.pcOf off) k) = some (ws.getD k 0#32) := by
  have hj : 4 * ((off + 4 * k) / 4) = off + 4 * k := by omega
  have hc1 := hc.1
  have := FPLean.Spikes.VSum.fetchWord_of_codeAt ((off + 4 * k) / 4) hm.align (by omega)
    (by have := hm.place; omega) hca
  rw [hj, hc.2 k hk] at this
  rw [pcAt, pcOf_add]
  exact this

theorem canWrite_perm {m m' : Memory} (h : ∀ a, m'.perm a = m.perm a) :
    ∀ (n : Nat) (a : BitVec 64), m'.canWrite a n = m.canWrite a n := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    simp only [Mem.canWrite, Mem.allPerm] at ih ⊢
    rw [h, ih]

/-- The `stp` rule: the store changes the base state's memory, everything else as `Tr`. -/
theorem tr_stp {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} (h : Tr s0 t pc gr vr fl ps)
    (vt1 vt2 : BitVec 5) (off : BitVec 64) (hal : s0.spAligned = true)
    (hw1 : s0.mem.canWrite (s0.sp + off) 16 = true)
    (hw2 : s0.mem.canWrite (s0.sp + off + 16#64) 16 = true) :
    Tr (s0.setMem ((s0.mem.write128 (s0.sp + off) (vr vt1)).write128 (s0.sp + off + 16#64) (vr vt2)))
      (execInstPure (.stpSimd .Q128 vt1 vt2 (.Offset .sp off)) t) (pc + 4#64) gr vr fl ps := by
  have hal' : t.spAligned = true := by unfold CpuState.spAligned at *; rw [h.sp]; exact hal
  rw [exec_stpSP t vt1 vt2 off hal' (by rw [h.mem, h.sp]; exact hw1) (by rw [h.mem, h.sp]; exact hw2),
    h.mem, h.sp, show t.readVReg128 vt1 = vr vt1 from h.vregs vt1,
    show t.readVReg128 vt2 = vr vt2 from h.vregs vt2]
  exact ⟨h.run, (by show t.pc + 4#64 = pc + 4#64; rw [h.pc]), rfl, h.os, h.tp, h.ex, h.dit, h.sp,
    h.vl, h.fpsr, h.pst, h.regs, h.vregs⟩

theorem shl7 (n : Nat) : BitVec.ofNat 64 n <<< 7 = BitVec.ofNat 64 (128 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

theorem below_w128 {m : Memory} {x a : BitVec 64} {j : Nat} (v : BitVec 128) (h : (a - x).toNat < j)
    (hj : j + 16 ≤ 176) : (m.write128 (x + BitVec.ofNat 64 j) v).read8 a = m.read8 a := by
  apply read8_w128_far
  have hj' : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem frame_canWrite' {E : Env} {m : Memory} (hp : ∀ a, E.frame a → m.perm a = some Perm.rw)
    (j : Nat) (hj : j + 16 ≤ 176) : m.canWrite (E.spF + BitVec.ofNat 64 j) 16 = true := by
  apply allPerm_of
  intro k hk
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, hp _ (frame_at E (j := j + k) (by omega))]
  rfl

/-- `stp q, q, [sp, #j]` inside the frame: the new base state differs from the old one only in the
32 stored frame bytes, which read back as the two registers. -/
theorem tr_stpF {E : Env} {s0 t : State} {pc : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} (h : Tr s0 t pc gr vr fl ps)
    (vt1 vt2 : BitVec 5) (j : Nat) (hj : j + 32 ≤ 176) (hsp : s0.sp = E.spF)
    (hal : s0.spAligned = true) (hp : ∀ a, E.frame a → s0.mem.perm a = some Perm.rw) :
    ∃ s1 : State, Tr s1 (execInstPure (.stpSimd .Q128 vt1 vt2 (.Offset .sp (BitVec.ofNat 64 j))) t)
      (pc + 4#64) gr vr fl ps ∧ FrameOnly E s0.mem s1.mem ∧ s1.sp = s0.sp ∧ s1.fpsr = s0.fpsr ∧
      s1.sve.vlLen = s0.sve.vlLen ∧ s1.status = s0.status ∧
      s1.mem.read128 (E.spF + BitVec.ofNat 64 j) = vr vt1 ∧
      s1.mem.read128 (E.spF + BitVec.ofNat 64 (j + 16)) = vr vt2 ∧
      (∀ a, (a - E.spF).toNat < j → s1.mem.read8 a = s0.mem.read8 a) := by
  have e16 : E.spF + BitVec.ofNat 64 j + 16#64 = E.spF + BitVec.ofNat 64 (j + 16) := by
    rw [BitVec.add_assoc, ofNat_add]
  have hw1 := frame_canWrite' hp j (by omega)
  have hw2 := frame_canWrite' hp (j + 16) (by omega)
  refine ⟨_, tr_stp h vt1 vt2 _ hal (by rw [hsp]; exact hw1) (by rw [hsp, e16]; exact hw2), ?_, rfl,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [CpuState.setMem, hsp, e16]
    exact frameOnly_trans (frameOnly_w128 E _ j (by omega) _) (frameOnly_w128 E _ (j + 16) (by omega) _)
  · simp only [CpuState.setMem, hsp, e16]
    rw [read128_congr (m := (s0.mem.write128 (E.spF + BitVec.ofNat 64 j) (vr vt1))) (fun k hk =>
      below_w128 _ (by
        have hj' : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
        have hk' : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
        bv_omega) (by omega)), w128_read128]
  · simp only [CpuState.setMem, hsp, e16]
    exact w128_read128 _ _ _
  · intro a ha
    simp only [CpuState.setMem, hsp, e16]
    rw [below_w128 _ (by omega) (by omega), below_w128 _ ha (by omega)]

/-! ## `blkEntry` (`0x150–0x17c`) -/

theorem de0 : decode (entryWords.getD 0 0#32) = some (iMovi0 0#5) := rfl
theorem de1 : decode (entryWords.getD 1 0#32) =
    some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 0#5) .LSL 7) := rfl
theorem de2 : decode (entryWords.getD 2 0#32) = some (.stpSimd .Q128 11#5 22#5 (.Offset .sp 0x70#64)) :=
  rfl
theorem de3 : decode (entryWords.getD 3 0#32) = some (.stpSimd .Q128 21#5 10#5 (.Offset .sp 0x90#64)) :=
  rfl
theorem de4 : decode (entryWords.getD 4 0#32) = some (iMovV 0#5 7#5) := rfl
theorem de5 : decode (entryWords.getD 5 0#32) = some (iMovV 0#5 6#5) := rfl
theorem de6 : decode (entryWords.getD 6 0#32) = some (iMovV 0#5 5#5) := rfl
theorem de7 : decode (entryWords.getD 7 0#32) = some (iMovV 0#5 4#5) := rfl
theorem de8 : decode (entryWords.getD 8 0#32) = some (iMovV 0#5 3#5) := rfl
theorem de9 : decode (entryWords.getD 9 0#32) = some (iMovV 0#5 2#5) := rfl
theorem de10 : decode (entryWords.getD 10 0#32) = some (iMovV 0#5 1#5) := rfl
theorem de11 : decode (entryWords.getD 11 0#32) = some .nop := rfl
theorem xe : ∀ k, k < 12 → decodeExt (entryWords.getD k 0#32) = none := by decide

theorem entry_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x150 entryWords) :
    ∀ E b a f, Region code E false (CutBlk E b a f) (CutBody E b a f) := by
  intro E b a f s hv _ hm hs
  obtain ⟨hpc, hmid, hblk, hx0, hlv, hb, hl1, hl2, hl3⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have hal := spAligned_of hmid.sp hm.spAl
  have h0 : Tr s s (pcAt (E.pcOf 0x150) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  refine reach_base h0.run (fetch_tr h0 (hc 0 (by decide))) de0 (xe 0 (by decide)) (iMovi0_ns _) ?_
  have h1 := (tr_movi0 h0 0#5).pc_eq (pcAt_succ _ 0)
  refine reach_base h1.run (fetch_tr h1 (hc 1 (by decide))) de1 (xe 1 (by decide))
    (by intro h; cases h) ?_
  have h2 := (tr_addR h1 0#5 9#5 0#5 7 (by decide) (by decide) (h1.regs 9#5) (h1.regs 0#5)).pc_eq
    (pcAt_succ _ 1)
  refine reach_base h2.run (fetch_tr h2 (hc 2 (by decide))) de2 (xe 2 (by decide))
    (by intro h; cases h) ?_
  -- the two stores (frame slots `0x70–0xaf`)
  have hp0 : ∀ a, E.frame a → s.mem.perm a = some Perm.rw := fun a ha => (hm.frameRW a ha).1
  obtain ⟨s1, h3, fo1, sp1, fp1, vl1, st1, r70, r80, lo1⟩ :=
    tr_stpF (E := E) h2 11#5 22#5 0x70 (by decide) hmid.sp hal hp0
  have h3 := h3.pc_eq (pcAt_succ _ 2)
  have hc3 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo1) hcw (by decide)
  refine reach_base h3.run (fetch_tr h3 (hc3 3 (by decide))) de3 (xe 3 (by decide))
    (by intro h; cases h) ?_
  obtain ⟨s2, h4, fo2, sp2, fp2, vl2, st2, r90, ra0, lo2⟩ :=
    tr_stpF (E := E) h3 21#5 10#5 0x90 (by decide) (sp1.trans hmid.sp)
      (by unfold CpuState.spAligned at *; rw [sp1]; exact hal)
      (fun a ha => (fo1.perm a).trans (hp0 a ha))
  have h4 := h4.pc_eq (pcAt_succ _ 3)
  have fo := frameOnly_trans fo1 fo2
  have hc4 := fetch_of_codeAt' hm (codeAt_frameOnly hm fo) hcw (by decide)
  refine reach_base h4.run (fetch_tr h4 (hc4 4 (by decide))) de4 (xe 4 (by decide))
    (iMovV_ns _ _) ?_
  have h5 := (tr_movV' h4 0#5 7#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 4)
  refine reach_base h5.run (fetch_tr h5 (hc4 5 (by decide))) de5 (xe 5 (by decide))
    (iMovV_ns _ _) ?_
  have h6 := (tr_movV' h5 0#5 6#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 5)
  refine reach_base h6.run (fetch_tr h6 (hc4 6 (by decide))) de6 (xe 6 (by decide))
    (iMovV_ns _ _) ?_
  have h7 := (tr_movV' h6 0#5 5#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 6)
  refine reach_base h7.run (fetch_tr h7 (hc4 7 (by decide))) de7 (xe 7 (by decide))
    (iMovV_ns _ _) ?_
  have h8 := (tr_movV' h7 0#5 4#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 7)
  refine reach_base h8.run (fetch_tr h8 (hc4 8 (by decide))) de8 (xe 8 (by decide))
    (iMovV_ns _ _) ?_
  have h9 := (tr_movV' h8 0#5 3#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 8)
  refine reach_base h9.run (fetch_tr h9 (hc4 9 (by decide))) de9 (xe 9 (by decide))
    (iMovV_ns _ _) ?_
  have h10 := (tr_movV' h9 0#5 2#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 9)
  refine reach_base h10.run (fetch_tr h10 (hc4 10 (by decide))) de10 (xe 10 (by decide))
    (iMovV_ns _ _) ?_
  have h11 := (tr_movV' h10 0#5 1#5 0#128 (by simp [upd])).pc_eq (pcAt_succ _ 10)
  refine reach_base h11.run (fetch_tr h11 (hc4 11 (by decide))) de11 (xe 11 (by decide))
    (by intro h; cases h) ?_
  have h12 := (tr_nop h11).pc_eq (pcAt_succ _ 11)
  -- the exit state
  have gk : ∀ i : BitVec 5, i ≠ 0#5 →
      upd s.regs.read 0#5 (s.regs.read 9#5 + s.regs.read 0#5 <<< 7) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  have lo : ∀ a, (a - E.spF).toNat < 0x70 → s2.mem.read8 a = s.mem.read8 a := fun a ha => by
    rw [lo2 a (by omega), lo1 a ha]
  have lo64 : ∀ c, c + 8 ≤ 0x70 →
      s2.mem.read64 (E.spF + BitVec.ofNat 64 c) = s.mem.read64 (E.spF + BitVec.ofNat 64 c) :=
    fun c hc => read64_congr fun k hk => lo _ (by
      rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)
  have hsl := hmid.slots
  simp only [Nat.reduceAdd] at r80 ra0
  refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [h12.mem]; exact fo) fun i h1 _ =>
      (h12.regs i).trans (gk i (by rintro rfl; exact absurd h1 (by decide))), ?_, ⟨h12.run,
      h12.sp.trans (sp2.trans (sp1.trans hmid.sp)), h12.vl.trans (vl2.trans (vl1.trans hmid.vl)),
      by rw [h12.fpsr, BitVec.or_zero, fp2, fp1, hmid.fpsr],
      ctl_congr hmid.ctl fun i hi => (h12.regs i).trans (gk i (by revert i; decide)),
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide)⟩,
    ⟨(h12.regs _).trans ((gk _ (by decide)).trans hblk.x5), (h12.regs _).trans ((gk _ (by decide)).trans hblk.x6),
      (h12.regs _).trans ((gk _ (by decide)).trans hblk.x10), (h12.regs _).trans ((gk _ (by decide)).trans hblk.x11),
      (h12.regs _).trans ((gk _ (by decide)).trans hblk.x20), (h12.regs _).trans ((gk _ (by decide)).trans hblk.x21)⟩,
    by rw [h12.regs, upd_eq, hmid.ctl.x9, hx0, shl7], hlv, hb, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [h12.pc]; unfold pcAt Env.pcOf; bv_omega
  · rw [h12.mem, ← hsl.fp]
    have := lo64 0 (by decide)
    simpa using this
  · rw [h12.mem, ← hsl.lr]; exact lo64 8 (by decide)
  · rw [h12.mem, ← hsl.g19]; exact lo64 0x10 (by decide)
  · rw [h12.mem, ← hsl.g20]; exact lo64 0x18 (by decide)
  · intro h; rw [h12.mem, ← hsl.g21 h]; exact lo64 0x20 (by decide)
  · intro k hk; rw [h12.mem, ← hsl.d k hk]; exact lo64 _ (by omega)
  · rw [h12.mem, read128_congr (m := s1.mem) fun k hk => lo2 _ (by
      rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)]
    rw [r70, upd_ne _ _ (by decide)]
    exact hl2 3 (by decide) (by decide)
  · rw [h12.mem, read128_congr (m := s1.mem) fun k hk => lo2 _ (by
      rw [BitVec.add_assoc, ofNat_add, sub_self_add, BitVec.toNat_ofNat]; omega)]
    rw [r80, upd_ne _ _ (by decide)]
    exact hl2 6 (by decide) (by decide)
  · rw [h12.mem, r90, upd_ne _ _ (by decide)]
    exact hl2 2 (by decide) (by decide)
  · rw [h12.mem, ra0, upd_ne _ _ (by decide)]
    exact hl3 1 (by decide) (by decide)
  · intro k hk
    rw [h12.vregs, accV_zeros]
    interval_cases k <;> simp [upd, accReg]
  · intro k hk _
    rw [h12.vregs]
    have hh := hl1 k hk (by simp)
    interval_cases k <;> simpa [upd, l1Reg] using hh
  · intro k hk _
    rw [h12.vregs]
    have hh := hl2 k hk (by simp)
    interval_cases k <;> simpa [upd, l2Reg] using hh
  · intro k hk _
    rw [h12.vregs]
    have hh := hl3 k hk (by simp)
    interval_cases k <;> simpa [upd, l3Reg] using hh

/-! ## One outer iteration `0x150 → 0x28c` -/

theorem keep_ff {E : Env} {s t u : State} (h1 : Keep E false s t) (h2 : Keep E false t u) :
    Keep E false s u where
  perm a := (h2.perm a).trans (h1.perm a)
  mread a := (h2.mread a).trans (h1.mread a)
  lazy a := (h2.lazy a).trans (h1.lazy a)
  bytes a hf ho := (h2.bytes a hf ho).trans (h1.bytes a hf ho)
  hi i h1' h2' := (h2.hi i h1' h2').trans (h1.hi i h1' h2')

/-- Two regions in sequence (the entry disjointness carries `MemOK` across the first). -/
theorem region_seq {code : List (BitVec 8)} {E : Env} {P Q R : State → Prop} (hd : Disj code E)
    (h1 : Region code E false P Q) (h2 : Region code E false Q R) : Region code E false P R :=
  fun s hv _ hm hp => StepReachesExt.trans (h1 s hv hd hm hp) fun t ⟨hk, hq⟩ =>
    StepReachesExt.trans (h2 t hv hd (memOK_keep hm hd hk) hq) fun _ ⟨hk', hr⟩ =>
      StepReachesExt.here ⟨keep_ff hk hk', hr⟩

/-- The code words of the outer iteration, at their offsets. -/
structure OuterWords (code : List (BitVec 8)) : Prop where
  entry : CodeHasWords code 0x150 entryWords
  body : CodeHasWords code 0x180 bodyWords
  reload : CodeHasWords code 0x1c4 reloadWords
  prom : CodeHasWords code 0x1d0 promWords
  zl1 : CodeHasWords code 0x484 zl1Words
  count : CodeHasWords code 0x280 countWords

/-- **One block of the outer loop, `0x150 → 0x28c`** (absolute `0x33dc500 → 0x33dc63c`), proved
from the code words: block entry with the two spills, Spike A's body loop, the reload, Spike B's
promotion step, the block counter. Levels after: `promote … (blkRows …)`, i.e. one step of
`Schedule.blocks`; flags: the body's and the promotion's ORed in. -/
theorem outer_iter {code : List (BitVec 8)} (hw : OuterWords code) (E : Env) (hd : Disj code E)
    (b : Nat) (a : Levels) (f : BitVec 32) :
    Region code E false (CutBlk E b a f) fun t =>
      if (b + 2) * E.S ≤ E.m then
        CutBlk E (b + 1) (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a))
          (f ||| loopFlags E.x (zeros 32) (b * E.S) E.S |||
            promFlags E.x E.lp ((b + 1) * E.S) (blkRows E b a)) t
      else
        CutBlkDone E (b + 1) (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a))
          (f ||| loopFlags E.x (zeros 32) (b * E.S) E.S |||
            promFlags E.x E.lp ((b + 1) * E.S) (blkRows E b a)) t :=
  region_seq hd (entry_field hw.entry E b a f) <|
    region_seq hd (body_field hw.body E b a f) <|
      region_seq hd (reload_field hw.reload E b a _) <|
        region_seq hd (prom_field hw.prom hw.zl1 E b a _) (count_field hw.count E b _ _)

end FPLean.Spikes.Integration
