-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Cascade.Block

/-!
# Spike B: `promoteStep : PromoteStep` (untrusted, proved)

See `Block.lean` for the structure. This file: the model side of each path (`promote_A/B/C`,
flag lemmas), the exit lemma `post_of_tr`, and the proof.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.Cascade

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail FPLean.Spikes.Body

variable {OsExt VmExt : Type}

/-! ## Model, per path -/

theorem promote_A (lp i : Nat) (a : Levels) (h : i &&& ((2 ^ lp - 1) <<< lp) ≠ 0) :
    promote 32 lp i a = ⟨zeros 32, addVec a.l1 a.l0, a.l2, a.l3⟩ := by
  simp [promote, h]

theorem promote_B (lp i : Nat) (a : Levels) (h1 : ¬ i &&& ((2 ^ lp - 1) <<< lp) ≠ 0)
    (h2 : i &&& ((2 ^ lp - 1) <<< (2 * lp)) ≠ 0) :
    promote 32 lp i a = ⟨zeros 32, zeros 32, addVec a.l2 (addVec a.l1 a.l0), a.l3⟩ := by
  simp only [promote, h1, h2, ↓reduceIte, ne_eq, not_false_eq_true]

theorem promote_C (lp i : Nat) (a : Levels) (h1 : ¬ i &&& ((2 ^ lp - 1) <<< lp) ≠ 0)
    (h2 : ¬ i &&& ((2 ^ lp - 1) <<< (2 * lp)) ≠ 0) :
    promote 32 lp i a =
      ⟨zeros 32, zeros 32, zeros 32, addVec a.l3 (addVec a.l2 (addVec a.l1 a.l0))⟩ := by
  simp only [promote, h1, h2, ↓reduceIte]

theorem promFlags_A (x : Nat → BitVec 32) (lp i : Nat) (a : Levels)
    (h : i &&& ((2 ^ lp - 1) <<< lp) ≠ 0) : promFlags x lp i a = foldFlags x a.l1 a.l0 := by
  simp [promFlags, h]

theorem promFlags_B (x : Nat → BitVec 32) (lp i : Nat) (a : Levels)
    (h1 : ¬ i &&& ((2 ^ lp - 1) <<< lp) ≠ 0) (h2 : i &&& ((2 ^ lp - 1) <<< (2 * lp)) ≠ 0) :
    promFlags x lp i a = foldFlags x a.l1 a.l0 ||| foldFlags x a.l2 (addVec a.l1 a.l0) := by
  simp only [promFlags, h1, h2, ↓reduceIte, ne_eq, not_false_eq_true]

theorem promFlags_C (x : Nat → BitVec 32) (lp i : Nat) (a : Levels)
    (h1 : ¬ i &&& ((2 ^ lp - 1) <<< lp) ≠ 0) (h2 : ¬ i &&& ((2 ^ lp - 1) <<< (2 * lp)) ≠ 0) :
    promFlags x lp i a = foldFlags x a.l1 a.l0 ||| foldFlags x a.l2 (addVec a.l1 a.l0) |||
      foldFlags x a.l3 (addVec a.l2 (addVec a.l1 a.l0)) := by
  simp only [promFlags, h1, h2, ↓reduceIte]

theorem runFlags8 (x : Nat → BitVec 32) (d s : List SumTree) (f : BitVec 32) :
    runFlags x d s [0, 1, 2, 3, 4, 5, 6, 7] f = f ||| foldFlags x d s := by
  simp only [runFlags, List.foldl_cons, List.foldl_nil]
  exact fold_flags' x d s f

theorem runFlags7 (x : Nat → BitVec 32) (d s : List SumTree) (f : BitVec 32) :
    runFlags x d s [0, 1, 2, 3, 4, 5, 6] (runFlags x d s [7] f) = f ||| foldFlags x d s := by
  simp only [runFlags, List.foldl_cons, List.foldl_nil]
  exact fold_flags_7 x d s f

theorem accV_zeros (x : Nat → BitVec 32) (k : Nat) : accV x (zeros 32) k = 0#128 := by
  have e : ∀ n, ((zeros 32).getD n .zero).eval x = 0#32 := by
    intro n
    simp only [zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  simp only [accV, lanes4, e]
  rfl

theorem and_bne_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a &&& BitVec.ofNat 64 b != 0#64) = true) ↔ b &&& a ≠ 0 := by
  have hab : a &&& b < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  have e : BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [e, bne_iff_ne, ne_eq, ne_eq, Nat.and_comm b a]
  refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-! ## Register-file lookups -/

theorem rmiss {dst R : Nat → BitVec 5} {ks K : List Nat} {val : Nat → BitVec 128}
    {vr : BitVec 5 → BitVec 128} (h : ∀ k ∈ K, ∀ k' ∈ ks, dst k' ≠ R k) {k : Nat} (hk : k ∈ K) :
    regsAfter dst ks val vr (R k) = vr (R k) :=
  regsAfter_miss dst val (R k) ks vr (fun k' hk' => h k hk k' hk')

theorem rhit {dst : Nat → BitVec 5} {ks : List Nat} {val : Nat → BitVec 128}
    {vr : BitVec 5 → BitVec 128} (h : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, dst k₁ = dst k₂ → k₁ = k₂) {k : Nat}
    (hk : k ∈ ks) : regsAfter dst ks val vr (dst k) = val k :=
  regsAfter_hit dst val ks vr k hk h

theorem umiss {R : Nat → BitVec 5} {K : List Nat} {r : BitVec 5} {v : BitVec 128}
    {vr : BitVec 5 → BitVec 128} (h : ∀ k ∈ K, R k ≠ r) {k : Nat} (hk : k ∈ K) :
    upd vr r v (R k) = vr (R k) := by
  simp [upd, h k hk]

theorem rconst {dst R : Nat → BitVec 5} {ks K : List Nat} {v : BitVec 128} {vr : BitVec 5 → BitVec 128}
    (h : ∀ k ∈ K, ∃ k' ∈ ks, dst k' = R k) {k : Nat} (hk : k ∈ K) :
    regsAfter dst ks (fun _ => v) vr (R k) = v := by
  have : ∀ (ks : List Nat) (vr : BitVec 5 → BitVec 128), (∃ b ∈ ks, dst b = R k) →
      regsAfter dst ks (fun _ => v) vr (R k) = v := by
    intro ks
    induction ks with
    | nil => intro _ h; simp at h
    | cons a ks ih =>
      intro vr h
      simp only [regsAfter, List.foldl_cons] at ih ⊢
      by_cases hm : ∃ b ∈ ks, dst b = R k
      · exact ih _ hm
      · have ha : dst a = R k := by
          obtain ⟨b, hb, eb⟩ := h
          rcases List.mem_cons.1 hb with hb | hb
          · exact hb ▸ eb
          · exact absurd ⟨b, hb, eb⟩ hm
        have hn : ∀ b ∈ ks, dst b ≠ R k := fun b hb eb => hm ⟨b, hb, eb⟩
        have := regsAfter_miss dst (fun _ => v) (R k) ks (upd vr (dst a) v) hn
        simp only [regsAfter] at this; rw [this]; simp [upd, ha]
  exact this ks vr (h k hk)

theorem m8 {k : Nat} (hk : k < 8) : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by simp; omega

theorem bne_ns (off : BitVec 64) : Instr.bCond .NE off ≠ .system false 0#16 := by intro h; cases h

theorem pcA (base : BitVec 64) : pcAt base 9 + 0x8c#64 = pcAt base 44 := by unfold pcAt; bv_omega
theorem pcZ (base : BitVec 64) : pcAt base 19 + 0x268#64 = pcAt base 173 := by unfold pcAt; bv_omega
theorem pcB (base : BitVec 64) : pcAt base 181 + 0xfffffffffffffddc#64 = pcAt base 44 := by
  unfold pcAt; bv_omega

/-! ## The exit -/

theorem post_of_tr [VmMeta VmExt] {s u : CpuState OsExt VmExt} {base : BitVec 64}
    {x : Nat → BitVec 32} {lp i : Nat} {a : Levels} {vr : BitVec 5 → BitVec 128} {fl : BitVec 32}
    {ps : PState} (h : Tr s u (pcAt base 44) s.regs.read vr fl ps) (P : Levels)
    (hP : promote 32 lp i a = P)
    (h0 : ∀ k, k < 8 → vr (accReg k) = accV x a.l0 k)
    (h1 : ∀ k, k < 8 → vr (l1Reg k) = accV x P.l1 k)
    (h2 : ∀ k, k < 8 → vr (l2Reg k) = accV x P.l2 k)
    (h3 : ∀ k, k < 8 → vr (l3Reg k) = accV x P.l3 k)
    (hfl : fl = promFlags x lp i a)
    (hps : ps = if i &&& ((2 ^ lp - 1) <<< lp) ≠ 0 then
      AtomSep.logicalPState (s.regs.read 20#5 &&& s.regs.read 6#5)
      else AtomSep.logicalPState (s.regs.read 11#5 &&& s.regs.read 6#5)) :
    PromPost s base x lp i a u := by
  subst hP
  refine ⟨h.run, h.pc, h.mem, h.os, h.tp, h.ex, h.dit, h.sp, h.vl, h.regs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [h.vregs]; exact h0 k hk
  · intro k hk; rw [h.vregs]; exact h1 k hk
  · intro k hk; rw [h.vregs]; exact h2 k hk
  · intro k hk; rw [h.vregs]; exact h3 k hk
  · rw [h.fpsr, hfl]
  · rw [h.pst, hps]

/-! ## The proof -/

set_option maxHeartbeats 4000000 in
theorem promoteStep : PromoteStep := by
  intro OsExt VmExt _ prog s base x lp i a hl0 hl1 hl2 hl3 hi hm hpre
  have hc := hpre.code
  have hm1 : (2 ^ lp - 1) <<< lp < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt ?_ hm
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hL1 := addVec_length a.l1 a.l0 hl1 hl0
  have hL2 := addVec_length a.l2 _ hl2 hL1
  have h0 : Tr s s (pcAt base 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hpre.run).pc_eq (by rw [hpre.pc]; simp [pcAt])
  -- level 1 += level 0
  refine foldRun prog _ s base promW s.regs.read s.pstate x a.l1 a.l0 hl1 hl0 accReg l1Reg
    [0, 1, 2, 3, 4, 5, 6, 7] 0 s _ _ (fun i hi => fetchW hc _ (by simp at hi; omega)) dec8
    (by decide) (by decide) (by decide) (by decide)
    (fun k hk => ⟨hpre.l1 k (by simp at hk; omega), hpre.l0 k (by simp at hk; omega)⟩) h0 ?_
  intro t1 h1
  have h1 := h1.pc_eq (show pcAt base (0 + 8) = pcAt base 8 from rfl)
  refine reach_base h1.run (fetchT h1 hc (by decide)) d8 d8x (iTst_ns _ _) ?_
  have h2 := (tr_tst h1 20#5 6#5 (h1.regs 20#5) (h1.regs 6#5)).pc_eq (pcAt_succ base 8)
  refine reach_base h2.run (fetchT h2 hc (by decide)) d9 d9x (bne_ns _) ?_
  have hb := tr_bcond 0x8c#64 h2
  rw [AtomSep.conditionHolds_NE_logicalPState] at hb
  by_cases c1 : i &&& ((2 ^ lp - 1) <<< lp) ≠ 0
  · -- path A: stop after level 1
    have cb : (s.regs.read 20#5 &&& s.regs.read 6#5 != 0#64) = true := by
      rw [hpre.x20, hpre.x6]; exact (and_bne_iff _ _ hm1 hi).2 c1
    simp only [cb, ↓reduceIte] at hb
    refine StepReachesExt.here (post_of_tr (hb.pc_eq (pcA base)) _ (promote_A lp i a c1) ?_ ?_ ?_ ?_ ?_ ?_)
    · intro k hk; rw [rmiss (by decide) (m8 hk)]; exact hpre.l0 k hk
    · intro k hk; rw [rhit (by decide) (m8 hk)]
    · intro k hk; rw [rmiss (by decide) (m8 hk)]; exact hpre.l2 k hk
    · intro k hk; rw [rmiss (by decide) (m8 hk)]; exact hpre.l3 k hk
    · rw [runFlags8, BitVec.zero_or, promFlags_A x lp i a c1]
    · simp only [c1, ne_eq, not_false_eq_true, ↓reduceIte]
  have cb : ¬ (s.regs.read 20#5 &&& s.regs.read 6#5 != 0#64) = true := by
    rw [hpre.x20, hpre.x6]; exact fun h => c1 ((and_bne_iff _ _ hm1 hi).1 h)
  simp only [cb, Bool.false_eq_true, ↓reduceIte] at hb
  have h10 := hb.pc_eq (pcAt_succ base 9)
  -- level 2 += level 1
  refine foldRun prog _ s base promW s.regs.read _ x a.l2 (addVec a.l1 a.l0) hl2 hL1 l1Reg l2Reg
    [0, 1, 2, 3, 4, 5, 6, 7] 10 _ _ _ (fun i hi => fetchW hc _ (by simp at hi; omega)) dec18
    (by decide) (by decide) (by decide) (by decide) ?_ h10 ?_
  · intro k hk
    exact ⟨by rw [rmiss (by decide) hk]; exact hpre.l2 k (by simp at hk; omega), rhit (by decide) hk⟩
  intro t2 h2
  have h2 := h2.pc_eq (show pcAt base (10 + 8) = pcAt base 18 from rfl)
  refine reach_base h2.run (fetchT h2 hc (by decide)) d18 d18x (iTst_ns _ _) ?_
  have h3 := (tr_tst h2 11#5 6#5 (h2.regs 11#5) (h2.regs 6#5)).pc_eq (pcAt_succ base 18)
  refine reach_base h3.run (fetchT h3 hc (by decide)) d19 d19x (bne_ns _) ?_
  have hb := tr_bcond 0x268#64 h3
  rw [AtomSep.conditionHolds_NE_logicalPState] at hb
  by_cases c2 : i &&& ((2 ^ lp - 1) <<< (2 * lp)) ≠ 0
  · -- path B: stop after level 2 (zero level 1 at 0x834)
    have cb : (s.regs.read 11#5 &&& s.regs.read 6#5 != 0#64) = true := by
      rw [hpre.x11, hpre.x6]; exact (and_bne_iff _ _ hm hi).2 c2
    simp only [cb, ↓reduceIte] at hb
    have z0 := hb.pc_eq (pcZ base)
    refine reach_base z0.run (fetchT z0 hc (by decide)) d173 d173x (iMovi0_ns _) ?_
    have z1 := (tr_movi0 z0 12#5).pc_eq (pcAt_succ base 173)
    refine movRun prog _ s base promW s.regs.read _ _ 12#5 0#128 zReg' [0, 1, 2, 3, 4, 5, 6] 174 _ _
      (fun i hi => fetchW hc _ (by simp at hi; omega)) dec174 (by decide) (by simp [upd]) z1 ?_
    intro t3 z2
    have z2 := z2.pc_eq (show pcAt base (174 + 7) = pcAt base 181 from rfl)
    refine reach_base z2.run (fetchT z2 hc (by decide)) d181 d181x (b_ns _) ?_
    have z3 := (tr_b z2 0xfffffffffffffddc#64).pc_eq (pcB base)
    refine StepReachesExt.here (post_of_tr z3 _ (promote_B lp i a c1 c2) ?_ ?_ ?_ ?_ ?_ ?_)
    · intro k hk
      rw [rmiss (by decide) (m8 hk), umiss (by decide) (m8 hk), rmiss (by decide) (m8 hk),
        rmiss (by decide) (m8 hk)]
      exact hpre.l0 k hk
    · intro k hk
      rw [accV_zeros]
      by_cases h7 : k = 7
      · subst h7
        rw [rmiss (K := [7]) (by decide) (by simp)]
        simp [upd, l1Reg]
      · exact rconst (K := [0, 1, 2, 3, 4, 5, 6]) (by decide) (by simp; omega)
    · intro k hk
      rw [rmiss (by decide) (m8 hk), umiss (by decide) (m8 hk), rhit (by decide) (m8 hk)]
    · intro k hk
      rw [rmiss (by decide) (m8 hk), umiss (by decide) (m8 hk), rmiss (by decide) (m8 hk),
        rmiss (by decide) (m8 hk)]
      exact hpre.l3 k hk
    · rw [runFlags8, runFlags8, BitVec.zero_or, promFlags_B x lp i a c1 c2]
    · simp only [c1, ↓reduceIte]
  have cb : ¬ (s.regs.read 11#5 &&& s.regs.read 6#5 != 0#64) = true := by
    rw [hpre.x11, hpre.x6]; exact fun h => c2 ((and_bne_iff _ _ hm hi).1 h)
  simp only [cb, Bool.false_eq_true, ↓reduceIte] at hb
  have h20 := hb.pc_eq (pcAt_succ base 19)
  -- path C: level 3 += level 2 (accumulator 7 first), zero levels 2 and 1
  refine foldRun prog _ s base promW s.regs.read _ x a.l3 (addVec a.l2 (addVec a.l1 a.l0)) hl3 hL2
    l2Reg l3Reg [7] 20 _ _ _ (fun i hi => fetchW hc _ (by simp at hi; omega)) dec20
    (by decide) (by decide) (by decide) (by decide) ?_ h20 ?_
  · intro k hk
    exact ⟨by
      rw [rmiss (K := [7]) (by decide) hk, rmiss (K := [7]) (by decide) hk]
      exact hpre.l3 k (by simp at hk; omega), rhit (by decide) (m8 (by simp at hk; omega))⟩
  intro t3 h21
  have h21 := h21.pc_eq (show pcAt base (20 + 1) = pcAt base 21 from rfl)
  refine reach_base h21.run (fetchT h21 hc (by decide)) d21 d21x (iMovi0_ns _) ?_
  have h22 := (tr_movi0 h21 8#5).pc_eq (pcAt_succ base 21)
  refine foldRun prog _ s base promW s.regs.read _ x a.l3 (addVec a.l2 (addVec a.l1 a.l0)) hl3 hL2
    l2Reg l3Reg [0, 1, 2, 3, 4, 5, 6] 22 _ _ _ (fun i hi => fetchW hc _ (by simp at hi; omega))
    dec22 (by decide) (by decide) (by decide) (by decide) ?_ h22 ?_
  · intro k hk
    refine ⟨?_, ?_⟩
    · rw [umiss (by decide) hk, rmiss (by decide) hk, rmiss (by decide) hk, rmiss (by decide) hk]
      exact hpre.l3 k (by simp at hk; omega)
    · rw [umiss (by decide) hk, rmiss (by decide) hk, rhit (by decide) (m8 (by simp at hk; omega))]
  intro t4 h29
  have h29 := h29.pc_eq (show pcAt base (22 + 7) = pcAt base 29 from rfl)
  refine movRun prog _ s base promW s.regs.read _ _ 8#5 0#128 zReg
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 29 _ _
    (fun i hi => fetchW hc _ (by simp at hi; omega)) dec29 (by decide) ?_ h29 ?_
  · rw [regsAfter_miss _ _ _ _ _ (by decide)]; simp [upd]
  intro t5 h44
  have h44 := h44.pc_eq (show pcAt base (29 + 15) = pcAt base 44 from rfl)
  refine StepReachesExt.here (post_of_tr h44 _ (promote_C lp i a c1 c2) ?_ ?_ ?_ ?_ ?_ ?_)
  · intro k hk
    rw [rmiss (by decide) (m8 hk), rmiss (by decide) (m8 hk), umiss (by decide) (m8 hk),
      rmiss (by decide) (m8 hk), rmiss (by decide) (m8 hk), rmiss (by decide) (m8 hk)]
    exact hpre.l0 k hk
  · intro k hk
    rw [accV_zeros]; exact rconst (by decide) (m8 hk)
  · intro k hk
    rw [accV_zeros]
    by_cases h7 : k = 7
    · subst h7
      rw [rmiss (K := [7]) (by decide) (by simp), rmiss (K := [7]) (by decide) (by simp)]
      simp [upd, l2Reg]
    · exact rconst (K := [0, 1, 2, 3, 4, 5, 6]) (by decide) (by simp; omega)
  · intro k hk
    by_cases h7 : k = 7
    · subst h7
      rw [rmiss (K := [7]) (by decide) (by simp), rmiss (K := [7]) (by decide) (by simp),
        umiss (K := [7]) (by decide) (by simp), rhit (by decide) (by simp)]
    · have hk7 : k ∈ [0, 1, 2, 3, 4, 5, 6] := by simp; omega
      rw [rmiss (by decide) hk7, rhit (by decide) hk7]
  · rw [runFlags7, runFlags8, runFlags8, BitVec.zero_or, promFlags_C x lp i a c1 c2]
  · simp only [c1, ↓reduceIte]

end FPLean.Spikes.Cascade
