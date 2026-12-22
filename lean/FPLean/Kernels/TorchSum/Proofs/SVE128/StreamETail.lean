import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem

/-!
# Phase 2, stream E: `sveTail` (field of `RegionFactsOpen`)

Six setup instructions (`0x3d8–0x3ec`), then the proved full-state block `Spikes/SveTail`
(`sveTailBlock`) at `0x3f0` on the last `n - 4 iv ≤ 7` elements (an odd leftover vector, then `n % 4`).
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-! ## Model: the block's left fold is `addSeq` / `seqFlags` -/

theorem foldl_flags (xs : List (BitVec 32)) : ∀ (a f : BitVec 32),
    (xs.foldl addStep (a, f)).1 = (tailFold xs a).1 ∧
    (xs.foldl addStep (a, f)).2 = f ||| (tailFold xs a).2 := by
  induction xs with
  | nil => intro a f; exact ⟨rfl, by simp [tailFold]⟩
  | cons y ys ih =>
    intro a f
    obtain ⟨h1, h2⟩ := ih (fpAdd32F a y).1 (f ||| (fpAdd32F a y).2)
    obtain ⟨h3, h4⟩ := ih (fpAdd32F a y).1 (0#32 ||| (fpAdd32F a y).2)
    refine ⟨h1.trans h3.symm, h2.trans ?_⟩
    show _ = f ||| (List.foldl addStep (addStep (a, 0#32) y) ys).2
    rw [show addStep (a, 0#32) y = ((fpAdd32F a y).1, 0#32 ||| (fpAdd32F a y).2) from rfl, h4,
      BitVec.zero_or, BitVec.or_assoc]

theorem tailFold_seq (xs : List (BitVec 32)) : ∀ (cnt lo : Nat) (acc : SumTree), lo + cnt = xs.length →
    (tailFold (xs.drop lo) (acc.eval (V2.xsFun xs))).1 = (addSeq acc lo cnt).eval (V2.xsFun xs) ∧
    (tailFold (xs.drop lo) (acc.eval (V2.xsFun xs))).2 = seqFlags (V2.xsFun xs) acc lo cnt := by
  intro cnt
  induction cnt with
  | zero =>
    intro lo acc h
    rw [List.drop_eq_nil_of_le (by omega)]; exact ⟨rfl, rfl⟩
  | succ cnt ih =>
    intro lo acc h
    have hlt : lo < xs.length := by omega
    have hx : V2.xsFun xs lo = xs[lo] := by simp [V2.xsFun, hlt]
    rw [List.drop_eq_getElem_cons hlt]
    obtain ⟨i1, i2⟩ := ih (lo + 1) (.add acc (.leaf lo)) (by omega)
    have e : (SumTree.add acc (.leaf lo)).eval (V2.xsFun xs) = (fpAdd32F (acc.eval (V2.xsFun xs)) xs[lo]).1 := by
      rw [← hx]; rfl
    have ft : topFlag (V2.xsFun xs) (.add acc (.leaf lo)) = (fpAdd32F (acc.eval (V2.xsFun xs)) xs[lo]).2 := by
      rw [← hx]; rfl
    obtain ⟨f1, f2⟩ := foldl_flags (xs.drop (lo + 1)) (fpAdd32F (acc.eval (V2.xsFun xs)) xs[lo]).1
      (0#32 ||| (fpAdd32F (acc.eval (V2.xsFun xs)) xs[lo]).2)
    rw [e] at i1 i2
    refine ⟨f1.trans i1, f2.trans ?_⟩
    rw [i2, BitVec.zero_or, seqFlags, ft]

/-! ## The field -/

/-- `0x3d8–0x408`: the SVE scalar tail. -/
theorem sveTail_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x3d8 sveTailWords) :
    ∀ E ps f, Region code E false (fun s => CutTail E 0x3d8 ps f s ∧ 4 * E.iv < E.n)
      (CutStore E ps (addSeq .zero (4 * E.iv) (E.n - 4 * E.iv))
        (f ||| seqFlags E.x .zero (4 * E.iv) (E.n - 4 * E.iv))) := by
  intro E ps f s hv _ hm hs
  obtain ⟨⟨hpc, hmid, hlen, hv0, hv1, hx0, hx5⟩, hlt⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h3 : E.n - 4 * E.iv ≤ 7 := by
    obtain ⟨d, hd, hq, hn⟩ := q_split E
    unfold Env.iv; unfold Env.q at hq; omega
  have hnl : E.xs.length = E.n := rfl
  have h0 : Tr s s (pcAt (E.pcOf 0x3d8) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 8#5) (.gpr 30#5) .LSL 0)
  have h1 := (tr_addR' h0 6#5 8#5 30#5 0).pc_eq (pcAt_succ _ 0)
  rw [show s.regs.read 8#5 + s.regs.read 30#5 <<< 0 = 0#64 by
    rw [hmid.ctl.x8, hmid.ctl.x30, BitVec.shiftLeft_zero]; unfold Env.x30v; bv_omega] at h1
  bstep h1, hc, 1, (.simdImmShift false false 0#4 0#3 0#5 0#5 2#5)
  have h2 := (tr_moviD h1 2#5).pc_eq (pcAt_succ _ 1)
  bstep h2, hc, 2, (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 6#5) (.gpr 0#5) .LSL 4)
  have h3' := (tr_addR' h2 6#5 6#5 0#5 4).pc_eq (pcAt_succ _ 2)
  rw [upd_eq, upd_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 6#5), hx0, BitVec.zero_add, shlN] at h3'
  bstep h3', hc, 3, (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0)
  have h4 := (tr_movz h3' .W64 0#5 0#16).pc_eq (pcAt_succ _ 3)
  bstep h4, hc, 4, (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 17#5) (.gpr 6#5) .LSL 0)
  have h5 := (tr_addR' h4 6#5 17#5 6#5 0).pc_eq (pcAt_succ _ 4)
  bstep h5, hc, 5, (.addSubShift .W64 .SUB (.gpr 5#5) (.gpr 3#5) (.gpr 5#5) .LSL 0)
  have h6 := (tr_subR h5 5#5 3#5 5#5).pc_eq (pcAt_succ _ 5)
  generalize (execInstPure _ _ : State) = t at h6 ⊢
  -- the registers at `0x3f0`
  have r0 : t.regs.read 0#5 = 0#64 := by rw [h6.regs]; simp [upd]
  have r5 : t.regs.read 5#5 = BitVec.ofNat 64 (E.n - 4 * E.iv) := by
    rw [h6.regs, upd_eq]
    simp (decide := true) only [upd, ↓reduceIte]
    rw [hmid.ctl.x3, hx5, subN (by omega)]
  have r6 : t.regs.read 6#5 = E.inP + BitVec.ofNat 64 (4 * (4 * E.iv)) := by
    rw [h6.regs]
    simp (decide := true) only [upd, ↓reduceIte]
    rw [hmid.ctl.x17, BitVec.shiftLeft_zero]; congr 2; omega
  have rk : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 5#5 → i ≠ 6#5 → t.regs.read i = s.regs.read i := by
    intro i a b c
    rw [h6.regs]; simp only [upd, a, b, c, ↓reduceIte]
  have hdl : (E.xs.drop (4 * E.iv)).length = E.n - 4 * E.iv := by rw [List.length_drop]; rfl
  have hbytes : ∀ i (hi : i < (FPLean.Spikes.Sum.floatBytes E.xs).length),
      (s.mem.perm (E.inP + BitVec.ofNat 64 i)).r = true ∧ s.mem.isLazyFree (E.inP + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (E.inP + BitVec.ofNat 64 i) = (FPLean.Spikes.Sum.floatBytes E.xs)[i] := by
    intro i hi
    have hl : (FPLean.Spikes.Sum.floatBytes E.xs).length = 4 * E.n := FPLean.Spikes.Sum.floatBytes_length E.xs
    obtain ⟨p, mr, v⟩ := hm.input i (by omega)
    refine ⟨p, isLazyFree_of_meta mr, ?_⟩
    rw [v]
    have hi' : i < (List.flatMap leBytes32 E.xs).length := hi
    simp only [V2.floatBytes, FPLean.Spikes.Sum.floatBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  have hdata := tailData_of_bytes hbytes
  have hpre : TailPre t (pcAt (E.pcOf 0x3d8) 6) (E.xs.drop (4 * E.iv)) (SumTree.zero.eval (V2.xsFun E.xs))
      (E.inP + BitVec.ofNat 64 (4 * (4 * E.iv))) := by
    refine ⟨h6.run, h6.pc, h6.vl.trans hmid.vl, ?_, r0, by rw [hdl]; exact r5, r6, by omega, ?_, ?_⟩
    · intro k hk
      have e : pcAt (pcAt (E.pcOf 0x3d8) 6) k = pcAt (E.pcOf 0x3d8) (6 + k) := by
        simp only [pcAt, BitVec.add_assoc, ofNat_add]; congr 2; omega
      rw [e, h6.mem, hc (6 + k) (by show 6 + k < 13; omega)]
      interval_cases k <;> rfl
    · intro i hi
      obtain ⟨c, v⟩ := hdata (4 * E.iv + i) (by omega)
      rw [BitVec.add_assoc, ofNat_add, show 4 * (4 * E.iv) + 4 * i = 4 * (4 * E.iv + i) by omega, h6.mem]
      exact ⟨c, v.trans (by rw [List.getElem_drop])⟩
    · show (t.vregs.read 2#5).truncate 32 = _
      rw [h6.vregs, upd_eq]; rfl
  refine StepReachesExt.trans (sveTailBlock Program.pureMem t _ _ _ _ hpre) fun u hu => ?_
  obtain ⟨urun, upc, uvl, umem, _, _, _, _, usp, uv2, ufp, _, _, uregs, uvregs⟩ := hu
  obtain ⟨m1, m2⟩ := tailFold_seq E.xs (E.n - 4 * E.iv) (4 * E.iv) .zero (by omega)
  have ur : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 5#5 → i ≠ 6#5 → u.regs.read i = s.regs.read i :=
    fun i a b c => (uregs i a).trans (rk i a b c)
  have umem' : u.mem = s.mem := umem.trans h6.mem
  refine StepReachesExt.here ⟨keep_of_frameOnly hm (by rw [umem']; exact frameOnly_refl _ _) fun i h1 _ =>
      ur i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) (by rintro rfl; simp at h1), ?_,
    ⟨urun, (usp.trans h6.sp).trans hmid.sp, uvl, ?_,
      ctl_congr hmid.ctl fun i hi => ur i (by revert i; decide) (by revert i; decide) (by revert i; decide),
      slots_congr umem' hmid.slots, fun h => (ur _ (by decide) (by decide) (by decide)).trans (hmid.x21 h)⟩,
    hlen, ?_, ?_, ?_⟩
  · rw [upc]; unfold pcAt Env.pcOf; bv_omega
  · rw [ufp, h6.fpsr, BitVec.or_zero, hmid.fpsr, m2, BitVec.or_assoc]; rfl
  · rw [uvregs _ (by decide) (by decide), h6.vregs, upd_ne _ _ (by decide)]; exact hv0
  · rw [uvregs _ (by decide) (by decide), h6.vregs, upd_ne _ _ (by decide)]; exact hv1
  · rw [uv2, m1]
    apply BitVec.eq_of_toNat_eq; simp; rfl

end FPLean.Kernels.SVE128
