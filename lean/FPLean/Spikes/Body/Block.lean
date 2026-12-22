-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Steps
import FPLean.Spikes.Body.Model

/-!
# Spike A: proof of `BodyIter` (untrusted, proved)

The 17 body instructions are executed one by one over `StepExt` with the full-state invariant `Tr`
(`Steps.lean`): nine base steps by `reach_base` (AlphaProof's `execInstPure`) and eight vector
`FADD .4S` steps by `StepReachesExt.ext_step` (trusted `execFaddV4S`). The final register file
is then matched against the model with `fadd_accV` (`Model.lean`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace FPLean.Spikes.Body

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail FPLean.Spikes.VSum

/-! ## Decoding the 17 words -/

theorem d0 : decode 0xad402c0a#32 = some (iLdp 10#5 11#5 0#64) := rfl
theorem d1 : decode 0xad425416#32 = some (iLdp 22#5 21#5 0x40#64) := rfl
theorem d2 : decode 0x91020000#32 = some iAdd80 := rfl
theorem d4 : decode 0x3cda000a#32 = some (iLdur 10#5 0xffffffffffffffa0#64) := rfl
theorem d6 : decode 0x3cde000b#32 = some (iLdur 11#5 0xffffffffffffffe0#64) := rfl
theorem d8 : decode 0x3cdb000a#32 = some (iLdur 10#5 0xffffffffffffffb0#64) := rfl
theorem d12 : decode 0x3cdf000a#32 = some (iLdur 10#5 0xfffffffffffffff0#64) := rfl
theorem d15 : decode 0xeb05001f#32 = some iCmp := rfl
theorem d16 : decode 0x54fffe01#32 = some (.bCond .NE 0xffffffffffffffc0#64) := rfl

theorem x0' : decodeExt 0xad402c0a#32 = none := by decide
theorem x1' : decodeExt 0xad425416#32 = none := by decide
theorem x2' : decodeExt 0x91020000#32 = none := by decide
theorem x4' : decodeExt 0x3cda000a#32 = none := by decide
theorem x6' : decodeExt 0x3cde000b#32 = none := by decide
theorem x8' : decodeExt 0x3cdb000a#32 = none := by decide
theorem x12' : decodeExt 0x3cdf000a#32 = none := by decide
theorem x15' : decodeExt 0xeb05001f#32 = none := by decide
theorem x16' : decodeExt 0x54fffe01#32 = none := by decide

theorem f3 : decodeExt 0x4e2ad421#32 = some (.faddV4S 10#5 1#5 1#5) := by decide
theorem f5 : decodeExt 0x4e2bd442#32 = some (.faddV4S 11#5 2#5 2#5) := by decide
theorem f7 : decodeExt 0x4e2ad463#32 = some (.faddV4S 10#5 3#5 3#5) := by decide
theorem f9 : decodeExt 0x4e36d4a5#32 = some (.faddV4S 22#5 5#5 5#5) := by decide
theorem f10 : decodeExt 0x4e35d4c6#32 = some (.faddV4S 21#5 6#5 6#5) := by decide
theorem f11 : decodeExt 0x4e2ad484#32 = some (.faddV4S 10#5 4#5 4#5) := by decide
theorem f13 : decodeExt 0x4e2bd4e7#32 = some (.faddV4S 11#5 7#5 7#5) := by decide
theorem f14 : decodeExt 0x4e2ad400#32 = some (.faddV4S 10#5 0#5 0#5) := by decide

theorem bcondNE_ns (off : BitVec 64) : Instr.bCond .NE off ≠ .system false 0#16 := by
  intro h; cases h

/-! ## Addresses of the eight chunks -/

theorem ad0 (p : BitVec 64) : p + 0#64 = p + BitVec.ofNat 64 (16 * 0) := rfl
theorem ad1 (p : BitVec 64) : p + 0#64 + 16#64 = p + BitVec.ofNat 64 (16 * 1) := by bv_omega
theorem ad4 (p : BitVec 64) : p + 0x40#64 = p + BitVec.ofNat 64 (16 * 4) := rfl
theorem ad5 (p : BitVec 64) : p + 0x40#64 + 16#64 = p + BitVec.ofNat 64 (16 * 5) := by bv_omega
theorem ad2 (p : BitVec 64) : p + 0x80#64 + 0xffffffffffffffa0#64 = p + BitVec.ofNat 64 (16 * 2) := by
  bv_omega
theorem ad6 (p : BitVec 64) : p + 0x80#64 + 0xffffffffffffffe0#64 = p + BitVec.ofNat 64 (16 * 6) := by
  bv_omega
theorem ad3 (p : BitVec 64) : p + 0x80#64 + 0xffffffffffffffb0#64 = p + BitVec.ofNat 64 (16 * 3) := by
  bv_omega
theorem ad7 (p : BitVec 64) : p + 0x80#64 + 0xfffffffffffffff0#64 = p + BitVec.ofNat 64 (16 * 7) := by
  bv_omega

theorem pc_back (base : BitVec 64) : pcAt base 16 + 0xffffffffffffffc0#64 = base := by
  unfold pcAt; bv_omega

/-! ## The block -/

set_option maxHeartbeats 4000000 in
theorem bodyIter : BodyIter := by
  intro OsExt VmExt _ prog s base p x acc r hl hpre
  obtain ⟨hrun, hpc, hc, hx0, hacc, hdata⟩ := hpre
  have h0 : Tr s s (pcAt base 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hrun).pc_eq (by rw [hpc]; simp [pcAt])
  have hg0 : s.regs.read 0#5 = p := hx0
  -- 0: ldp q10, q11, [x0]
  have hf := fetch_of_tr h0 hc (by decide)
  refine reach_base h0.run hf d0 x0' (iLdp_ns _ _ _) ?_
  have h1 := (tr_ldp h0 10#5 11#5 0#64 (by rw [hg0, ad0]; exact (hdata 0 (by omega)).1)
    (by rw [hg0, ad1]; exact (hdata 1 (by omega)).1)).pc_eq (pcAt_succ base 0)
  -- 1: ldp q22, q21, [x0, #0x40]
  have hf := fetch_of_tr h1 hc (by decide)
  refine reach_base h1.run hf d1 x1' (iLdp_ns _ _ _) ?_
  have h2 := (tr_ldp h1 22#5 21#5 0x40#64 (by rw [hg0, ad4]; exact (hdata 4 (by omega)).1)
    (by rw [hg0, ad5]; exact (hdata 5 (by omega)).1)).pc_eq (pcAt_succ base 1)
  -- 2: add x0, x0, #0x80
  have hf := fetch_of_tr h2 hc (by decide)
  refine reach_base h2.run hf d2 x2' iAdd80_ns ?_
  have h3 := (tr_add80 h2).pc_eq (pcAt_succ base 2)
  have hg3 : upd s.regs.read 0#5 (s.regs.read 0#5 + 0x80#64) 0#5 = p + 0x80#64 := by
    simp [upd, hg0]
  -- 3: fadd v1.4s, v1.4s, v10.4s
  have hf := fetch_of_tr h3 hc (by decide)
  refine StepReachesExt.ext_step h3.run hf f3 ?_
  have h4 := (tr_fadd h3 10#5 1#5 1#5).pc_eq (pcAt_succ base 3)
  -- 4: ldur q10, [x0, #-0x60]
  have hf := fetch_of_tr h4 hc (by decide)
  refine reach_base h4.run hf d4 x4' (iLdur_ns _ _) ?_
  have h5 := (tr_ldur h4 10#5 0xffffffffffffffa0#64
    (by rw [hg3, ad2]; exact (hdata 2 (by omega)).1)).pc_eq (pcAt_succ base 4)
  -- 5: fadd v2.4s, v2.4s, v11.4s
  have hf := fetch_of_tr h5 hc (by decide)
  refine StepReachesExt.ext_step h5.run hf f5 ?_
  have h6 := (tr_fadd h5 11#5 2#5 2#5).pc_eq (pcAt_succ base 5)
  -- 6: ldur q11, [x0, #-0x20]
  have hf := fetch_of_tr h6 hc (by decide)
  refine reach_base h6.run hf d6 x6' (iLdur_ns _ _) ?_
  have h7 := (tr_ldur h6 11#5 0xffffffffffffffe0#64
    (by rw [hg3, ad6]; exact (hdata 6 (by omega)).1)).pc_eq (pcAt_succ base 6)
  -- 7: fadd v3.4s, v3.4s, v10.4s
  have hf := fetch_of_tr h7 hc (by decide)
  refine StepReachesExt.ext_step h7.run hf f7 ?_
  have h8 := (tr_fadd h7 10#5 3#5 3#5).pc_eq (pcAt_succ base 7)
  -- 8: ldur q10, [x0, #-0x50]
  have hf := fetch_of_tr h8 hc (by decide)
  refine reach_base h8.run hf d8 x8' (iLdur_ns _ _) ?_
  have h9 := (tr_ldur h8 10#5 0xffffffffffffffb0#64
    (by rw [hg3, ad3]; exact (hdata 3 (by omega)).1)).pc_eq (pcAt_succ base 8)
  -- 9: fadd v5.4s, v5.4s, v22.4s
  have hf := fetch_of_tr h9 hc (by decide)
  refine StepReachesExt.ext_step h9.run hf f9 ?_
  have h10 := (tr_fadd h9 22#5 5#5 5#5).pc_eq (pcAt_succ base 9)
  -- 10: fadd v6.4s, v6.4s, v21.4s
  have hf := fetch_of_tr h10 hc (by decide)
  refine StepReachesExt.ext_step h10.run hf f10 ?_
  have h11 := (tr_fadd h10 21#5 6#5 6#5).pc_eq (pcAt_succ base 10)
  -- 11: fadd v4.4s, v4.4s, v10.4s
  have hf := fetch_of_tr h11 hc (by decide)
  refine StepReachesExt.ext_step h11.run hf f11 ?_
  have h12 := (tr_fadd h11 10#5 4#5 4#5).pc_eq (pcAt_succ base 11)
  -- 12: ldur q10, [x0, #-0x10]
  have hf := fetch_of_tr h12 hc (by decide)
  refine reach_base h12.run hf d12 x12' (iLdur_ns _ _) ?_
  have h13 := (tr_ldur h12 10#5 0xfffffffffffffff0#64
    (by rw [hg3, ad7]; exact (hdata 7 (by omega)).1)).pc_eq (pcAt_succ base 12)
  -- 13: fadd v7.4s, v7.4s, v11.4s
  have hf := fetch_of_tr h13 hc (by decide)
  refine StepReachesExt.ext_step h13.run hf f13 ?_
  have h14 := (tr_fadd h13 11#5 7#5 7#5).pc_eq (pcAt_succ base 13)
  -- 14: fadd v0.4s, v0.4s, v10.4s
  have hf := fetch_of_tr h14 hc (by decide)
  refine StepReachesExt.ext_step h14.run hf f14 ?_
  have h15 := (tr_fadd h14 10#5 0#5 0#5).pc_eq (pcAt_succ base 14)
  -- 15: cmp x0, x5
  have hf := fetch_of_tr h15 hc (by decide)
  refine reach_base h15.run hf d15 x15' iCmp_ns ?_
  have h16 := (tr_cmp h15).pc_eq (pcAt_succ base 15)
  -- 16: b.ne
  have hf := fetch_of_tr h16 hc (by decide)
  refine reach_base h16.run hf d16 x16' (bcondNE_ns _) ?_
  have h17 := tr_bcond 0xffffffffffffffc0#64 h16
  refine StepReachesExt.here ?_
  -- the post-condition
  have hd0 : s.mem.read128 (s.regs.read 0#5 + 0#64) = rowV x r 0 := by
    rw [hg0, ad0]; exact (hdata 0 (by omega)).2
  have hd1 : s.mem.read128 (s.regs.read 0#5 + 0#64 + 16#64) = rowV x r 1 := by
    rw [hg0, ad1]; exact (hdata 1 (by omega)).2
  have hd4 : s.mem.read128 (s.regs.read 0#5 + 0x40#64) = rowV x r 4 := by
    rw [hg0, ad4]; exact (hdata 4 (by omega)).2
  have hd5 : s.mem.read128 (s.regs.read 0#5 + 0x40#64 + 16#64) = rowV x r 5 := by
    rw [hg0, ad5]; exact (hdata 5 (by omega)).2
  have hd2 : s.mem.read128 (p + 0x80#64 + 0xffffffffffffffa0#64) = rowV x r 2 := by
    rw [ad2]; exact (hdata 2 (by omega)).2
  have hd6 : s.mem.read128 (p + 0x80#64 + 0xffffffffffffffe0#64) = rowV x r 6 := by
    rw [ad6]; exact (hdata 6 (by omega)).2
  have hd3 : s.mem.read128 (p + 0x80#64 + 0xffffffffffffffb0#64) = rowV x r 3 := by
    rw [ad3]; exact (hdata 3 (by omega)).2
  have hd7 : s.mem.read128 (p + 0x80#64 + 0xfffffffffffffff0#64) = rowV x r 7 := by
    rw [ad7]; exact (hdata 7 (by omega)).2
  have ha : ∀ k, k < 8 → s.vregs.read (accReg k) = accV x acc k := hacc
  have ha0 := ha 0 (by omega); have ha1 := ha 1 (by omega); have ha2 := ha 2 (by omega)
  have ha3 := ha 3 (by omega); have ha4 := ha 4 (by omega); have ha5 := ha 5 (by omega)
  have ha6 := ha 6 (by omega); have ha7 := ha 7 (by omega)
  simp only [accReg] at ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hg5 : upd s.regs.read 0#5 (s.regs.read 0#5 + 0x80#64) 5#5 = s.regs.read 5#5 := rfl
  rw [hg3, hg5, AtomSep.conditionHolds_NE_subPState] at h17
  simp only [upd] at h17
  simp (config := { decide := true }) only [↓reduceIte, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, ha0, ha1, ha2, ha3, ha4, ha5, ha6,
    ha7] at h17
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨e0, g0⟩ := fadd_accV x acc r 0 hl (by omega)
  obtain ⟨e1, g1⟩ := fadd_accV x acc r 1 hl (by omega)
  obtain ⟨e2, g2⟩ := fadd_accV x acc r 2 hl (by omega)
  obtain ⟨e3, g3⟩ := fadd_accV x acc r 3 hl (by omega)
  obtain ⟨e4, g4⟩ := fadd_accV x acc r 4 hl (by omega)
  obtain ⟨e5, g5⟩ := fadd_accV x acc r 5 hl (by omega)
  obtain ⟨e6, g6⟩ := fadd_accV x acc r 6 hl (by omega)
  obtain ⟨e7, g7⟩ := fadd_accV x acc r 7 hl (by omega)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, g0, g1, g2, g3, g4, g5, g6, g7] at h17
  refine ⟨h17.run, ?_, h17.mem, h17.os, h17.tp, h17.ex, h17.dit, h17.sp, h17.vl, ?_, ?_, ?_, ?_, ?_,
    h17.pst⟩
  · rw [h17.pc]
    by_cases he : p + 0x80#64 = s.regs.read 5#5
    · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact pcAt_succ base 16
    · simp only [he, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
      exact pc_back base
  · rw [h17.regs]; simp [upd, hg0]
  · intro i hi; rw [h17.regs]; simp [upd, hi]
  · intro k hk; rw [h17.vregs]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals simp (config := { decide := true }) only [accReg, upd, ↓reduceIte]
  · intro i hi
    rw [h17.vregs]
    have hne : ∀ j : BitVec 5, bodyWrites j = true → i ≠ j := by
      intro j hj h
      subst h
      rw [hj] at hi
      exact Bool.noConfusion hi
    simp only [upd, hne 0#5 (by decide), hne 1#5 (by decide), hne 2#5 (by decide),
      hne 3#5 (by decide), hne 4#5 (by decide), hne 5#5 (by decide), hne 6#5 (by decide),
      hne 7#5 (by decide), hne 10#5 (by decide), hne 11#5 (by decide), hne 21#5 (by decide),
      hne 22#5 (by decide), ↓reduceIte]
  · rw [h17.fpsr, ← body_flags]

end FPLean.Spikes.Body
