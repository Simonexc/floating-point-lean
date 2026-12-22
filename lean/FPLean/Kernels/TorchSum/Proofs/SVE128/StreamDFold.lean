import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem
import FPLean.Kernels.TorchSum.Proofs.SVE128.KitLoop

/-!
# Phase 2, stream D: `fold` (`0x3b4–0x3d4`)
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

namespace StreamD

theorem fadd_lanes' (A B : Nat → BitVec 32) :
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
theorem adds8' (x : Nat → BitVec 32) (T : List SumTree) (h : T.length = 32) :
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

/-! ## One fold step on columns -/

theorem fs_lt (ps : List SumTree) (k c : Nat) (h : ps.length = 32) (hk : k * 4 + 8 ≤ 32) (hc : c < 8) :
    (foldStep ps k).getD c .zero =
      addOrd ((k, c / 4) ∈ Variant.neonWheel.foldSwapped) (ps.getD c .zero) (ps.getD (4 * k + c) .zero) := by
  have h1 : c < ps.length := by omega
  have h2 : 4 * k + c < ps.length := by omega
  have hz : ((ps.take 8).zip ((ps.drop (k * 4)).take 8))[c]? = some (ps[c], ps[4 * k + c]) := by
    rw [List.getElem?_zip_eq_some]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_take_of_lt hc, List.getElem?_eq_getElem h1]
    · rw [List.getElem?_take_of_lt hc, List.getElem?_drop, Nat.mul_comm k 4, List.getElem?_eq_getElem h2]
  unfold foldStep
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [List.length_zipWith, List.length_zip]; omega),
    List.getElem?_zipWith, List.getElem?_range hc, hz, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem fs_len (ps : List SumTree) (k : Nat) (h : ps.length = 32) (hk : k * 4 + 8 ≤ 32) :
    (foldStep ps k).length = 32 := (foldStep_parts (fun _ => 0#32) ps k h hk).2.2.1

theorem fs_ge (x : Nat → BitVec 32) (ps : List SumTree) (k j : Nat) (h : ps.length = 32) (hk : k * 4 + 8 ≤ 32)
    (hj : 2 ≤ j) : accV x (foldStep ps k) j = accV x ps j := by
  have hd := (foldStep_parts x ps k h hk).2.1
  have key : ∀ c, 8 ≤ c → (foldStep ps k).getD c .zero = ps.getD c .zero := fun c hc => by
    have := congrArg (fun l : List SumTree => l[c - 8]?) hd
    simp only [List.getElem?_drop, show 8 + (c - 8) = c by omega] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
  unfold accV lanes4
  simp only [key _ (show 8 ≤ 4 * j + 0 by omega), key _ (show 8 ≤ 4 * j + 1 by omega),
    key _ (show 8 ≤ 4 * j + 2 by omega), key _ (show 8 ≤ 4 * j + 3 by omega)]

/-- The four top flags of accumulator `j`. -/
def top4 (x : Nat → BitVec 32) (T : List SumTree) (j : Nat) : BitVec 32 :=
  topFlag x (T.getD (4 * j) .zero) ||| topFlag x (T.getD (4 * j + 1) .zero) |||
    topFlag x (T.getD (4 * j + 2) .zero) ||| topFlag x (T.getD (4 * j + 3) .zero)

theorem adds8_top4 (x : Nat → BitVec 32) (T : List SumTree) (h : T.length = 32) :
    addsFlags x (T.take 8) = top4 x T 0 ||| top4 x T 1 := adds8' x T h

theorem fs_fadd (x : Nat → BitVec 32) (ps : List SumTree) (k j a b : Nat) (sw : Bool) (h : ps.length = 32)
    (hk : k * 4 + 8 ≤ 32) (hj : j < 2) (hsw : decide ((k, j) ∈ Variant.neonWheel.foldSwapped) = sw)
    (ha : a = if sw then k + j else j) (hb : b = if sw then j else k + j) :
    FPLean.Spikes.VSum.faddV4SResult (accV x ps a) (accV x ps b) = accV x (foldStep ps k) j ∧
    FPLean.Spikes.VSum.faddV4SFlags (accV x ps a) (accV x ps b) = top4 x (foldStep ps k) j := by
  have col : ∀ l, l < 4 → (foldStep ps k).getD (4 * j + l) .zero =
      .add (ps.getD (4 * a + l) .zero) (ps.getD (4 * b + l) .zero) := fun l hl => by
    rw [fs_lt ps k _ h hk (by omega), show (4 * j + l) / 4 = j by omega, addOrd, hsw]
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      subst ha hb; congr 2; omega
    · simp only [↓reduceIte] at ha hb ⊢
      subst ha hb; congr 2; omega
  obtain ⟨e1, e2⟩ := fadd_lanes' (fun l => (ps.getD (4 * a + l) .zero).eval x)
    (fun l => (ps.getD (4 * b + l) .zero).eval x)
  have c0 := col 0 (by decide)
  have c1 := col 1 (by decide)
  have c2 := col 2 (by decide)
  have c3 := col 3 (by decide)
  unfold accV
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · unfold lanes4
    simp only [c0, c1, c2, c3, SumTree.eval]
  · rw [Nat.add_zero] at c0
    simp only [top4, c0, c1, c2, c3, topFlag, Nat.add_zero]

end StreamD

open StreamD

/-- `0x3b4–0x3d4`: the accumulator fold and the scalar-tail test. -/
theorem fold_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x3b4 foldWords) :
    ∀ E ps f, Region code E false (CutFold E ps f) fun t =>
      if 4 * E.iv < E.n then CutTail E 0x3d8 (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) t
      else CutTail E 0x524 (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) t := by
  intro E ps f s hval _ hm hs
  obtain ⟨⟨hpc, hmid, hlen, hv⟩, hx0⟩ := hs
  have hn60 : E.n < 2 ^ 62 := by
    have := hval.2.1; simp only [V2.visMaxN] at this; omega
  have hiv : 4 * E.iv ≤ E.n := by
    obtain ⟨d, hd8, hq, hnT⟩ := q_split E
    have : 4 * E.q ≤ E.n := by unfold Env.q; omega
    unfold Env.iv; omega
  have l1 := fs_len ps 2 hlen (by decide)
  have l2 := fs_len _ 4 l1 (by decide)
  have l3 := fs_len _ 6 l2 (by decide)
  have r0 : s.vregs.read 0#5 = accV E.x ps 0 := hv 0 (by decide) (by simp)
  have r1 : s.vregs.read 3#5 = accV E.x ps 1 := hv 1 (by decide) (by simp)
  have r2 : s.vregs.read 6#5 = accV E.x ps 2 := hv 2 (by decide) (by simp)
  have r3 : s.vregs.read 5#5 = accV E.x ps 3 := hv 3 (by decide) (by simp)
  have r4 : s.vregs.read 7#5 = accV E.x (foldStep ps 2) 4 :=
    (hv 4 (by decide) (by simp)).trans (fs_ge _ _ _ _ hlen (by decide) (by decide)).symm
  have r5 : s.vregs.read 8#5 = accV E.x (foldStep ps 2) 5 :=
    (hv 5 (by decide) (by simp)).trans (fs_ge _ _ _ _ hlen (by decide) (by decide)).symm
  have r6 : s.vregs.read 2#5 = accV E.x (foldStep (foldStep ps 2) 4) 6 :=
    ((hv 6 (by decide) (by simp)).trans (fs_ge _ _ _ _ hlen (by decide) (by decide)).symm).trans
      (fs_ge _ _ _ _ l1 (by decide) (by decide)).symm
  have r7 : s.vregs.read 1#5 = accV E.x (foldStep (foldStep ps 2) 4) 7 :=
    ((hv 7 (by decide) (by simp)).trans (fs_ge _ _ _ _ hlen (by decide) (by decide)).symm).trans
      (fs_ge _ _ _ _ l1 (by decide) (by decide)).symm
  obtain ⟨p0, q0⟩ := fs_fadd E.x ps 2 0 0 2 false hlen (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨p1, q1⟩ := fs_fadd E.x ps 2 1 3 1 true hlen (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨p2, q2⟩ := fs_fadd E.x (foldStep ps 2) 4 0 0 4 false l1 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨p3, q3⟩ := fs_fadd E.x (foldStep ps 2) 4 1 1 5 false l1 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨p4, q4⟩ := fs_fadd E.x (foldStep (foldStep ps 2) 4) 6 0 0 6 false l2 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨p5, q5⟩ := fs_fadd E.x (foldStep (foldStep ps 2) 4) 6 1 1 7 false l2 (by decide) (by decide) (by decide) rfl rfl
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x3b4) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  refine StepReachesExt.ext_step (i := .faddV4S 6#5 0#5 0#5) (Tr.run h0) (fetch_tr h0 (hc 0 (by decide))) (by decide) ?_
  have h1 := (tr_faddV h0 6#5 0#5 0#5
    r0 r2).pc_eq (pcAt_succ _ 0)
  rw [p0, q0] at h1
  bstep h1, hc, 1, (.bitfield .W64 .UBFM (.gpr 5#5) (.gpr 0#5) 62 61)
  have h2 := (tr_bf h1 .UBFM 5#5 0#5 62 61 (v := BitVec.ofNat 64 (4 * E.iv))
    ((bf_lsl _ _ 2 (by decide) (by decide)).trans (by rw [hx0, shlN]; congr 1; omega))).pc_eq (pcAt_succ _ 1)
  refine StepReachesExt.ext_step (i := .faddV4S 3#5 5#5 3#5) (Tr.run h2) (fetch_tr h2 (hc 2 (by decide))) (by decide) ?_
  have h3 := (tr_faddV h2 3#5 5#5 3#5
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r3) (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r1)).pc_eq (pcAt_succ _ 2)
  rw [p1, q1] at h3
  refine StepReachesExt.ext_step (i := .faddV4S 7#5 0#5 0#5) (Tr.run h3) (fetch_tr h3 (hc 3 (by decide))) (by decide) ?_
  have h4 := (tr_faddV h3 7#5 0#5 0#5
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; rfl) (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r4)).pc_eq (pcAt_succ _ 3)
  rw [p2, q2] at h4
  refine StepReachesExt.ext_step (i := .faddV4S 8#5 3#5 3#5) (Tr.run h4) (fetch_tr h4 (hc 4 (by decide))) (by decide) ?_
  have h5 := (tr_faddV h4 8#5 3#5 3#5
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; rfl) (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r5)).pc_eq (pcAt_succ _ 4)
  rw [p3, q3] at h5
  refine StepReachesExt.ext_step (i := .faddV4S 2#5 0#5 0#5) (Tr.run h5) (fetch_tr h5 (hc 5 (by decide))) (by decide) ?_
  have h6 := (tr_faddV h5 2#5 0#5 0#5
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; rfl) (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r6)).pc_eq (pcAt_succ _ 5)
  rw [p4, q4] at h6
  refine StepReachesExt.ext_step (i := .faddV4S 1#5 3#5 1#5) (Tr.run h6) (fetch_tr h6 (hc 6 (by decide))) (by decide) ?_
  have h7 := (tr_faddV h6 1#5 3#5 1#5
    (by simp (config := { decide := true }) only [upd, ↓reduceIte]; rfl) (by simp (config := { decide := true }) only [upd, ↓reduceIte]; exact r7)).pc_eq (pcAt_succ _ 6)
  rw [p5, q5] at h7
  bstep h7, hc, 7, (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 5#5) .LSL 0)
  have h8 := (tr_cmpR' h7 3#5 5#5).pc_eq (pcAt_succ _ 7)
  have hg : ∀ i : BitVec 5, i ≠ 5#5 → upd s.regs.read 5#5 (BitVec.ofNat 64 (4 * E.iv)) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  rw [upd_eq, hg 3#5 (by decide), hmid.ctl.x3] at h8
  bstep h8, hc, 8, (.bCond .LE 0x150#64)
  have h9 := tr_bc h8 .LE 0x150#64
  rw [cond_le (by omega) (by omega)] at h9
  have hfl : 0#32 ||| top4 E.x (foldStep ps 2) 0 ||| top4 E.x (foldStep ps 2) 1 |||
      top4 E.x (foldStep (foldStep ps 2) 4) 0 ||| top4 E.x (foldStep (foldStep ps 2) 4) 1 |||
      top4 E.x (foldStep (foldStep (foldStep ps 2) 4) 6) 0 |||
      top4 E.x (foldStep (foldStep (foldStep ps 2) 4) 6) 1 = foldFlags3 E.x ps := by
    rw [foldFlags3, adds8_top4 _ _ l1, adds8_top4 _ _ l2, adds8_top4 _ _ l3, BitVec.zero_or]
    simp only [BitVec.or_assoc]
  rw [hfl] at h9
  have hM := mid_of_tr hmid h9 (fun i hi => hg i (by revert i; decide)) fun _ => hg _ (by decide)
  have fin : ∀ off, s.pc = E.pcOf 0x3b4 → (execInstPure (.bCond .LE 0x150#64) _).pc = E.pcOf off →
      CutTail E off (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) _ := fun off _ hp =>
    ⟨hp, hM, l3, by rw [h9.vregs]; simp (config := { decide := true }) only [upd, ↓reduceIte]; rfl,
      by rw [h9.vregs]; simp (config := { decide := true }) only [upd, ↓reduceIte]; rfl,
      by rw [h9.regs, hg _ (by decide)]; exact hx0, by rw [h9.regs, upd_eq]⟩
  refine StepReachesExt.here ⟨⟨fun a => by rw [h9.mem], fun a => by rw [h9.mem], fun a => by rw [h9.mem],
    fun a _ _ => by rw [h9.mem], fun i h1 _ => (h9.regs i).trans (hg i (by rintro rfl; simp at h1))⟩, ?_⟩
  by_cases hT : 4 * E.iv < E.n
  · simp only [hT, ↓reduceIte]
    refine fin _ hpc ?_
    rw [h9.pc, ite_eq_right (by simpa using hT)]
    unfold pcAt Env.pcOf; bv_omega
  · simp only [hT, ↓reduceIte]
    refine fin _ hpc ?_
    rw [h9.pc, ite_eq_left (by simpa using hT)]
    unfold pcAt Env.pcOf; bv_omega

end FPLean.Kernels.SVE128
