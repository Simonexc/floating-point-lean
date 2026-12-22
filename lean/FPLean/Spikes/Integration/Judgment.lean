-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Heap
import FPLean.Spikes.Integration.ModelValue
import FPLean.Kernels.TorchSum.Proofs.RealisableV2

/-!
# Integration skeleton: the headline (untrusted, proved)

`skeleton : RegionFacts code → ModelFacts → VisT1V2_SVE128 code`.

The judgment glue, both directions, proved here:
* **entry** (`V2.visPre ∗ R` → state facts): from the precondition's separating conjunction and the
  heap matching `s0.mem`, the pointer array and input are readable with their bytes, the output word
  and the 176-byte frame are read-write (`MemOK`), the output word holds `o` (`OutIs`), and code,
  pointer array, input, output word and frame are pairwise apart as needed (`Disj`); the entry
  registers give `CutEntry` (`x0 = data`, `x3 = n`, `x4 = 1`, `VL = 128` from `entryInv`);
* **exit** (state facts → `V2.visPost ∗ R`): the final heap is the entry heap with the output
  word's four bytes and the frame's bytes replaced by their final values (`Sim`); the caller's
  frame `R`, the pointer array and the input keep their cells, which lie outside the frame and the
  output word, where `Keep` says memory is unchanged;
* **stack frame and callee-saved registers**: `sp`, `x19..x29`, `D8..D15` from `CutRet` and `Keep`
  (`x22..x28` are never written); `x18` and `TPIDR_EL0` are unconstrained under `.sysv`.

`ModelFacts` (stated in this file) is the one model equality not proved in the time box: the regions'
flag chain equals the T1 model's `accFlags`; a pure statement about `Schedule` terms. The value
equality (`rmain_eq`, `ModelValue.lean`) is proved.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 Specs.Dsl FPLean.Trusted FPLean.TorchSum

/-- **Model hypothesis** (no code, no machine state; `E` is used only for `E.xs` and `E.o`): the OR
of the flags of the regions' additions, in code order (`Gmain`), is the T1 model's `accFlags`.
(The value half, `Rmain E = accSum …`, is proved: `rmain_eq`.) -/
structure ModelFacts : Prop where
  flags : ∀ E : Env, E.Valid → Gmain E = accFlags .neonWheel E.o E.n E.x

/-- The environment of one call. -/
def envOf (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64)
    (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 : State) : Env where
  entry := entry
  sp0 := s0.sp
  dataP := a.1
  inP := a.2.1
  outP := a.2.2
  xs := xs
  o := o
  fp := s0.regs.read 29#5
  lr := s0.regs.read 30#5
  g19 := s0.regs.read 19#5
  g20 := s0.regs.read 20#5
  g21 := s0.regs.read 21#5
  x1 := s0.regs.read 1#5
  x2 := s0.regs.read 2#5
  d := fun k => (s0.vregs.read (BitVec.ofNat 5 (8 + k))).truncate 64
  fpsr0 := s0.fpsr

theorem and15 (x : BitVec 64) : (x &&& 0xf#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (0xf#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem spF_al (s : State) (h : s.spAligned = true) : (s.sp - 176#64).toNat % 16 = 0 := by
  unfold CpuState.spAligned at h
  have h' : (s.sp &&& 0xf#64).toNat = 0 := by
    have := beq_iff_eq.1 h
    rw [show (0b1111#64 : BitVec 64) = 0xf#64 from rfl] at this
    rw [this]; rfl
  rw [and15] at h'
  rw [BitVec.toNat_sub]
  have := s.sp.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem rr (s : State) (i : BitVec 5) (hi : i ≠ 31#5) : s.readReg64 (.gpr i) = s.regs.read i := by
  simp [CpuState.readReg64, hi]

theorem inRegion_eq {base x : BitVec 64} {len : Nat} (h : InRegion base len x) :
    (x - base).toNat < len ∧ x = base + BitVec.ofNat 64 (x - base).toNat := by
  refine ⟨h, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have := x.isLt; have := base.isLt
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64)]
  omega

theorem cellOK_keep {E : Env} {b : Bool} {s t : State} (hk : Keep E b s t) {x : BitVec 64}
    (hf : ¬ E.frame x) (ho : ¬ E.out x) {c : HeapCell} (h : CellOK s.mem x c) : CellOK t.mem x c := by
  have hb := hk.bytes x hf (Or.inr ho)
  cases c with
  | rw v => exact ⟨hb.trans h.1, (hk.perm x).trans h.2.1, (hk.mread x).trans h.2.2⟩
  | ro v => exact ⟨hb.trans h.1, by rw [hk.perm]; exact h.2.1, (hk.mread x).trans h.2.2⟩
  | protNone => exact ⟨(hk.perm x).trans h.1, (hk.mread x).trans h.2⟩
  | lazy => exact (hk.perm x).trans h

theorem perm_rx_ne_rw : (some Perm.rx : Option Perm) ≠ some Perm.rw := by decide

theorem length_le64 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

/-- **The integration skeleton.** -/
theorem skeleton (code : List (BitVec 8)) (hR : RegionFacts code) (hM : ModelFacts) :
    VisT1V2_SVE128 code := by
  intro xs o entry halign hplace a R s0 hE _ hI hC hS
  obtain ⟨_, ⟨Hp, hRh, dPR, rfl, hpre, hRholds⟩, hm⟩ := hS
  obtain ⟨h0, hr0, d0, rfl, ⟨rfl, hφ⟩, hr0h⟩ := hpre
  obtain ⟨hptr, hr1, d1, rfl, hptrh, hr1h⟩ := hr0h
  obtain ⟨hin, hr2, d2, rfl, hinh, hr2h⟩ := hr1h
  obtain ⟨hout, hfr, d3, rfl, houth, ⟨mfr, hfrEq⟩⟩ := hr2h
  have hfrEq' : hfr = regionHeap (s0.sp - 176#64) 176 mfr := hfrEq
  subst hfrEq'
  set Hp : Heap := Heap.empty.union (hptr.union (hin.union (hout.union
    (regionHeap (s0.sp - 176#64) 176 mfr)))) with hHp
  -- the parts' cells are cells of the precondition heap `Hp` and of the whole heap
  have LPptr : ∀ x c, hptr.phys x = some c →
      Hp.phys x = some c := fun x c h => by rw [hHp, phys_union_none rfl]; exact phys_union_left h
  have LPin : ∀ x c, hin.phys x = some c →
      Hp.phys x = some c := fun x c h => by rw [hHp, phys_union_none rfl]; exact phys_union_right d1 (phys_union_left h)
  have LPout : ∀ x c, hout.phys x = some c →
      Hp.phys x = some c := fun x c h => by
    rw [hHp, phys_union_none rfl]; exact phys_union_right d1 (phys_union_right d2 (phys_union_left h))
  have LPfr : ∀ x c, (regionHeap (s0.sp - 176#64) 176 mfr).phys x = some c →
      Hp.phys x = some c := fun x c h => by
    rw [hHp, phys_union_none rfl]; exact phys_union_right d1 (phys_union_right d2 (phys_union_right d3 h))
  have L : ∀ x c, Hp.phys x = some c → (Hp.union hRh).phys x = some c := fun _ _ h => phys_union_left h
  obtain ⟨hx0, hx3, hx4, hn4, hnmax, hwrap⟩ := hφ
  let E := envOf xs o entry a s0
  have hv : E.Valid := ⟨hn4, hnmax, hwrap⟩
  have hfrCell : ∀ x, E.frame x → (regionHeap (s0.sp - 176#64) 176 mfr).phys x = some (.rw (mfr.read8 x)) :=
    fun x hx => by simp only [regionHeap]; exact ite_eq_left hx
  have houtCell : ∀ k, k < 4 → hout.phys (E.outP + BitVec.ofNat 64 k) = some (.rw ((leBytes32 o).getD k 0#8)) :=
    fun k hk => ptb_at _ _ _ houth k (by simpa [leBytes32] using hk)
  have hptrCell : ∀ k, k < 16 → hptr.phys (E.dataP + BitVec.ofNat 64 k) =
      some (.ro ((leBytes64 a.2.2 ++ leBytes64 a.2.1).getD k 0#8)) :=
    fun k hk => ptbRO_at _ _ _ hptrh k (by simpa [leBytes64] using hk)
  have hinCell : ∀ k, k < 4 * E.n → hin.phys (E.inP + BitVec.ofNat 64 k) =
      some (.ro ((V2.floatBytes xs).getD k 0#8)) :=
    fun k hk => ptbRO_at _ _ _ hinh k (by rw [length_floatBytes]; exact hk)
  have outIn : ∀ x, E.out x → ∃ k, k < 4 ∧ x = E.outP + BitVec.ofNat 64 k := fun x hx =>
    ⟨_, (inRegion_eq hx).1, (inRegion_eq hx).2⟩
  -- memory facts at entry
  have hmem : MemOK code E s0.mem := by
    refine ⟨hC, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun x hx => ?_, halign, hplace, spF_al s0 hE.2.2⟩
    · have := cellOK_of_matches hm (L _ _ (LPptr _ _ (hptrCell k hk)))
      exact ⟨this.2.1, this.2.2, this.1⟩
    · have := cellOK_of_matches hm (L _ _ (LPin _ _ (hinCell k hk)))
      exact ⟨this.2.1, this.2.2, this.1⟩
    · have := cellOK_of_matches hm (L _ _ (LPout _ _ (houtCell k hk)))
      exact ⟨this.2.1, this.2.2⟩
    · have := cellOK_of_matches hm (L _ _ (LPfr _ _ (hfrCell x hx)))
      exact ⟨this.2.1, this.2.2⟩
  have hout0 : OutIs E s0.mem o := fun k hk =>
    (cellOK_of_matches hm (L _ _ (LPout _ _ (houtCell k hk)))).1
  -- entry disjointness
  have notFrRO : ∀ x b, Hp.phys x = some (.ro b) → ¬ E.frame x := by
    intro x b h hx; rw [LPfr _ _ (hfrCell x hx)] at h; cases h
  have notOutRO : ∀ x b, Hp.phys x = some (.ro b) → ¬ E.out x := by
    intro x b h hx
    obtain ⟨k, hk, rfl⟩ := outIn x hx
    rw [LPout _ _ (houtCell k hk)] at h; cases h
  have hd : Disj code E := by
    refine ⟨fun k hk => ⟨fun hx => ?_, fun hx => ?_⟩, fun k hk => ⟨notFrRO _ _ (LPptr _ _ (hptrCell k hk)),
      notOutRO _ _ (LPptr _ _ (hptrCell k hk))⟩, fun k hk => ⟨notFrRO _ _ (LPin _ _ (hinCell k hk)),
      notOutRO _ _ (LPin _ _ (hinCell k hk))⟩, fun k hk hx => ?_⟩
    · exact perm_rx_ne_rw ((hC k hk).1.symm.trans (hmem.frameRW _ hx).1)
    · obtain ⟨j, hj, hjx⟩ := outIn _ hx
      exact perm_rx_ne_rw ((hC k hk).1.symm.trans (hjx ▸ (hmem.outRW j hj).1))
    · have := disj_rw_right d3 (hfrCell _ hx)
      rw [houtCell k hk] at this; cases this
  -- entry registers
  have hentry : CutEntry E s0 := by
    refine ⟨hE.2.1, hE.1, rfl, hI, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · rw [← rr s0 0#5 (by decide)]; exact hx0
    · rw [← rr s0 3#5 (by decide)]; exact hx3
    · rw [← rr s0 4#5 (by decide)]; exact hx4
  -- the composition, then the exit glue
  refine stepReachesExt_mono (fun sf hf => ?_) (core hR hv hd s0 hmem hentry)
  obtain ⟨hkp, hret, hoF⟩ := hf
  have hmemF := memOK_keep hmem hd hkp
  obtain ⟨hout', houth', sout⟩ := ptb_replace (leBytes32 o) (leBytes32 (Rmain E)) a.2.2 hout rfl houth
  have sfr := sim_region (s0.sp - 176#64) 176 mfr (Mem.ofFn fun x => sf.mem.read8 x)
  have s3 := sim_union sout sfr
  have s2 := sim_union (sim_refl hin) s3
  have s1 := sim_union (sim_refl hptr) s2
  have s0' := sim_union (sim_refl Heap.empty) s1
  have sH := sim_union s0' (sim_refl hRh)
  refine Or.inl ⟨⟨?_, hret.sp, hret.run⟩, ⟨⟨hret.sp, ?_⟩, trivial, trivial⟩, ?_⟩
  · rw [hret.pc, rr s0 30#5 (by decide)]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (rw [rr _ _ (by decide), rr _ _ (by decide)])
    · exact hret.x19
    · exact hret.x20
    · exact hret.x21
    · exact hkp.hi 22#5 (by decide) (by decide)
    · exact hkp.hi 23#5 (by decide) (by decide)
    · exact hkp.hi 24#5 (by decide) (by decide)
    · exact hkp.hi 25#5 (by decide) (by decide)
    · exact hkp.hi 26#5 (by decide) (by decide)
    · exact hkp.hi 27#5 (by decide) (by decide)
    · exact hkp.hi 28#5 (by decide) (by decide)
    · exact hret.x29
    · simp only [Specs.Dsl.calleeSavedVRegs]
      have e := fun k hk => (hret.d k hk)
      simp only [E, envOf] at e
      rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
        e 5 (by decide), e 6 (by decide), e 7 (by decide)]
  · refine ⟨_, ⟨_, hRh, disj_sim_left dPR s0', rfl, ⟨Rmain E, ⟨Heap.empty, _,
      disj_sim_right d0 s1, rfl, ⟨rfl, ?_⟩, ⟨hptr, _, disj_sim_right d1 s2, rfl, hptrh,
      ⟨hin, _, disj_sim_right d2 s3, rfl, hinh, ⟨hout', _, disj_sim_right (disj_sim_left d3 sout) sfr,
      rfl, houth', ⟨_, rfl⟩⟩⟩⟩⟩⟩, hRholds⟩, ?_⟩
    · refine ⟨rmain_eq E hv, ?_⟩
      rw [hret.fpsr, BitVec.zero_or, hM.flags E hv]; rfl
    · refine matches_of_cells (fun x c hc => ?_) (ghostValid_of_sim sH hm.2)
      rcases phys_union_some hc with hp | hr
      · rcases phys_union_some hp with he | hp
        · cases he
        rcases phys_union_some hp with hpt | hp
        · obtain ⟨k, hk, rfl, rfl⟩ := ptbRO_cells _ _ _ hptrh x c hpt
          have hk' : k < 16 := by simpa [leBytes64] using hk
          exact cellOK_keep hkp (hd.ptr k hk').1 (hd.ptr k hk').2
            (cellOK_of_matches hm (L _ _ (LPptr _ _ hpt)))
        rcases phys_union_some hp with hit | hp
        · obtain ⟨k, hk, rfl, rfl⟩ := ptbRO_cells _ _ _ hinh x c hit
          have hk' : k < 4 * E.n := by rw [length_floatBytes] at hk; exact hk
          exact cellOK_keep hkp (hd.input k hk').1 (hd.input k hk').2
            (cellOK_of_matches hm (L _ _ (LPin _ _ hit)))
        rcases phys_union_some hp with hot | hft
        · obtain ⟨k, hk, rfl, rfl⟩ := ptb_cells _ _ _ houth' x c hot
          have hk' : k < 4 := by simpa [leBytes32] using hk
          exact ⟨(hoF k hk').trans rfl, (hmemF.outRW k hk').1, (hmemF.outRW k hk').2⟩
        · simp only [regionHeap] at hft
          split at hft
          · rename_i hx
            cases hft
            exact ⟨by simp [Mem.ofFn, Mem.read8], (hmemF.frameRW x hx).1, (hmemF.frameRW x hx).2⟩
          · cases hft
      · have hc0 := cellOK_of_matches hm (phys_union_right dPR hr)
        have hnf : ¬ E.frame x := fun hx => by
          have := disj_rw_left dPR (LPfr _ _ (hfrCell x hx)); rw [hr] at this; cases this
        have hno : ¬ E.out x := fun hx => by
          obtain ⟨k, hk, rfl⟩ := outIn x hx
          have := disj_rw_left dPR (LPout _ _ (houtCell k hk)); rw [hr] at this; cases this
        exact cellOK_keep hkp hnf hno hc0

end FPLean.Spikes.Integration
