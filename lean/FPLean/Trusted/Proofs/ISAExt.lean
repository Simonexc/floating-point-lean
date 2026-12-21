import FPLean.Trusted.ISAExt

/-!
# Sanity lemmas for the trusted ISA extension (untrusted, proved)

* `fetchMem_eq_bind`: AlphaProof's fetch is `decode` of our `fetchWord`.
* `stepExt_iff_step`: on every state that does not fetch a claimed word, `StepExt = Step`
  (the extension agrees with AlphaProof on every encoding it does not touch).
* `stepExt_iff_of_ext`: on a claimed word, `StepExt` is deterministic and equals `execExt`.
* `stepsExt_of_steps`, `stepReachesExt_of_stepReaches`, `StepReachesExt.trans`: transfer of
  AlphaProof-level runs that avoid claimed words, and sequential composition.
* `decodeExt_eq_some_faddV4S_iff`, `decodeExt_eq_some_faddaS_iff`: exactly which words are claimed.
* `execFaddV4S_lane`, `execFaddV4S_fpsr`: vector `FADD` lane `e` is `fpAdd` of lanes `e`.
* `faddaLoop_eq_foldl`, `execFaddaS_allActive_vl128`: `FADDA` is the left fold of `fpAdd` over the
  active elements in index order.
-/

set_option autoImplicit false

namespace FPLean.Trusted

open AsmCore Arm64

/-! ## Fetch and the extended step relation -/

theorem fetchMem_eq_bind {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (m : Mem VmExt)
    (pc : BitVec 64) : prog.fetchMem m pc = (fetchWord m pc).bind decode := by
  unfold CpuProgram.fetchMem fetchWord
  split
  · rfl
  · split <;> rfl

/-- The extension agrees with AlphaProof's `Step` on every state that does not fetch a claimed
    word. -/
theorem stepExt_iff_step {OsExt VmExt : Type} [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {s s' : CpuState OsExt VmExt} (h : NoExtAt s) : StepExt prog s s' ↔ Step prog s s' := by
  constructor
  · intro hs
    cases hs with
    | base _ hstep => exact hstep
    | ext _ hfetch hdec => simp [h _ hfetch] at hdec
  · exact StepExt.base h

/-- On a claimed word, `StepExt` is deterministic and executes `execExt`. -/
theorem stepExt_iff_of_ext {OsExt VmExt : Type} [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {s s' : CpuState OsExt VmExt} {w : BitVec 32} {i : ExtInstr} (hrun : s.status = .Running)
    (hfetch : fetchWord s.mem s.pc = some w) (hdec : decodeExt w = some i) :
    StepExt prog s s' ↔ s' = execExt i s := by
  constructor
  · intro hs
    cases hs with
    | base hno _ => simp [hno _ hfetch] at hdec
    | ext _ hfetch' hdec' =>
      rw [hfetch] at hfetch'
      cases hfetch'
      rw [hdec] at hdec'
      cases hdec'
      rfl
  · rintro rfl
    exact StepExt.ext hrun hfetch hdec

/-- `Steps` runs whose states (except possibly the last) fetch no claimed word are `StepsExt`
    runs. -/
theorem stepsExt_of_steps {OsExt VmExt : Type} [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {s s' : CpuState OsExt VmExt} (h : Steps prog s s')
    (hno : ∀ t, Steps prog s t → (∃ t', Step prog t t') → NoExtAt t) : StepsExt prog s s' := by
  induction h with
  | refl => exact StepsExt.refl _
  | @step s1 s2 s3 h1 _ ih =>
    refine StepsExt.step (StepExt.base (hno s1 (Steps.refl _) ⟨_, h1⟩) h1) (ih ?_)
    intro t ht hex
    exact hno t (Steps.step h1 ht) hex

/-- Demonic reachability under AlphaProof's `Step` transfers to `StepExt` when no state that is
    not yet `done` fetches a claimed word. -/
theorem stepReachesExt_of_stepReaches {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    {s : CpuState OsExt VmExt} (h : StepReaches prog done s)
    (hno : ∀ t, Steps prog s t → ¬ done t → NoExtAt t) : StepReachesExt prog done s := by
  induction h with
  | here hd => exact StepReachesExt.here hd
  | @step s hrun hprog hnext ih =>
    by_cases hd : done s
    · exact StepReachesExt.here hd
    · have hs : NoExtAt s := hno s (Steps.refl _) hd
      refine StepReachesExt.step hrun ?_ ?_
      · obtain ⟨s', h'⟩ := hprog
        exact ⟨s', StepExt.base hs h'⟩
      · intro s' h'
        have h'' : Step prog s s' := (stepExt_iff_step hs).1 h'
        exact ih s' h'' (fun t ht hdt => hno t (Steps.step h'' ht) hdt)

/-- Sequential composition of demonic reachability. -/
theorem StepReachesExt.trans {OsExt VmExt : Type} [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {P Q : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt}
    (h : StepReachesExt prog P s) (hPQ : ∀ t, P t → StepReachesExt prog Q t) :
    StepReachesExt prog Q s := by
  induction h with
  | here hp => exact hPQ _ hp
  | step hrun hprog _ ih => exact StepReachesExt.step hrun hprog ih

/-- One extension step followed by a continuation. -/
theorem StepReachesExt.ext_step {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {Q : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt}
    {w : BitVec 32} {i : ExtInstr} (hrun : s.status = .Running)
    (hfetch : fetchWord s.mem s.pc = some w) (hdec : decodeExt w = some i)
    (hk : StepReachesExt prog Q (execExt i s)) : StepReachesExt prog Q s := by
  refine StepReachesExt.step hrun ⟨_, StepExt.ext hrun hfetch hdec⟩ ?_
  intro s' hs
  rw [(stepExt_iff_of_ext hrun hfetch hdec).1 hs]
  exact hk

/-! ## Which words are claimed -/

/-- Encoding of `FADD <Vd>.4S, <Vn>.4S, <Vm>.4S`. -/
def encFaddV4S (rm rn rd : BitVec 5) : BitVec 32 :=
  0b01001110001#11 ++ rm ++ 0b110101#6 ++ rn ++ rd

/-- Encoding of `FADDA <Sdn>, <Pg>, <Sdn>, <Zm>.S`. -/
def encFaddaS (pg : BitVec 3) (zm vdn : BitVec 5) : BitVec 32 :=
  0b0110010110011000001#19 ++ pg ++ zm ++ vdn

private theorem split5 (w : BitVec 32) :
    w = w.extractLsb' 21 11 ++ w.extractLsb' 16 5 ++ w.extractLsb' 10 6 ++ w.extractLsb' 5 5 ++
      w.extractLsb' 0 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

private theorem split4 (w : BitVec 32) :
    w = w.extractLsb' 13 19 ++ w.extractLsb' 10 3 ++ w.extractLsb' 5 5 ++ w.extractLsb' 0 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

private theorem ex_encFaddV4S (rm rn rd : BitVec 5) :
    (encFaddV4S rm rn rd).extractLsb' 21 11 = 0b01001110001#11 ∧
    (encFaddV4S rm rn rd).extractLsb' 16 5 = rm ∧
    (encFaddV4S rm rn rd).extractLsb' 10 6 = 0b110101#6 ∧
    (encFaddV4S rm rn rd).extractLsb' 5 5 = rn ∧
    (encFaddV4S rm rn rd).extractLsb' 0 5 = rd := by
  unfold encFaddV4S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    repeat' split
    all_goals first
      | omega
      | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
      | (simp only [decide_eq_true (by omega : i < _), Bool.true_and]; congr 1; omega)

private theorem ex_encFaddaS (pg : BitVec 3) (zm vdn : BitVec 5) :
    (encFaddaS pg zm vdn).extractLsb' 13 19 = 0b0110010110011000001#19 ∧
    (encFaddaS pg zm vdn).extractLsb' 10 3 = pg ∧
    (encFaddaS pg zm vdn).extractLsb' 5 5 = zm ∧
    (encFaddaS pg zm vdn).extractLsb' 0 5 = vdn := by
  unfold encFaddaS
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    repeat' split
    all_goals first
      | omega
      | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
      | (simp only [decide_eq_true (by omega : i < _), Bool.true_and]; congr 1; omega)

theorem decodeExt_eq_some_faddV4S_iff (w : BitVec 32) (rm rn rd : BitVec 5) :
    decodeExt w = some (.faddV4S rm rn rd) ↔ w = encFaddV4S rm rn rd := by
  constructor
  · intro h
    unfold decodeExt at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, ExtInstr.faddV4S.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hw := split5 w
      rw [hc.1, hc.2] at hw
      exact hw
    · split at h <;> simp at h
  · rintro rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := ex_encFaddV4S rm rn rd
    simp [decodeExt, h1, h2, h3, h4, h5]

theorem decodeExt_eq_some_faddaS_iff (w : BitVec 32) (pg : BitVec 3) (zm vdn : BitVec 5) :
    decodeExt w = some (.faddaS pg zm vdn) ↔ w = encFaddaS pg zm vdn := by
  constructor
  · intro h
    unfold decodeExt at h
    split at h
    · simp at h
    · split at h
      · rename_i _ hc
        simp only [Option.some.injEq, ExtInstr.faddaS.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hw := split4 w
        rw [hc] at hw
        exact hw
      · simp at h
  · rintro rfl
    obtain ⟨h1, h2, h3, h4⟩ := ex_encFaddaS pg zm vdn
    have hv : ¬ ((encFaddaS pg zm vdn).extractLsb' 21 11 = 0b01001110001#11 ∧
        (encFaddaS pg zm vdn).extractLsb' 10 6 = 0b110101#6) := by
      intro ⟨ha, _⟩
      have : (encFaddaS pg zm vdn).extractLsb' 21 11 =
          ((encFaddaS pg zm vdn).extractLsb' 13 19).extractLsb' 8 11 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_extractLsb']
        rw [decide_eq_true (by omega), decide_eq_true (by omega), Bool.true_and, Bool.true_and]
        congr 1
        omega
      rw [this, h1] at ha
      exact absurd ha (by decide)
    simp [decodeExt, hv, h1, h2, h3, h4]

/-! ## Vector `FADD .4S`: lane semantics -/

private theorem lane32_append (r3 r2 r1 r0 : BitVec 32) :
    lane32 (r3 ++ r2 ++ r1 ++ r0) 0 = r0 ∧ lane32 (r3 ++ r2 ++ r1 ++ r0) 1 = r1 ∧
    lane32 (r3 ++ r2 ++ r1 ++ r0) 2 = r2 ∧ lane32 (r3 ++ r2 ++ r1 ++ r0) 3 = r3 := by
  unfold lane32
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    repeat' split
    all_goals first
      | omega
      | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
      | (simp only [decide_eq_true (by omega : i < _), Bool.true_and]; congr 1; omega)

private theorem readVReg128_write_orFpsr_advancePC {OsExt VmExt : Type}
    (s : CpuState OsExt VmExt) (rd : BitVec 5) (v : BitVec 128) (f : BitVec 32) :
    (((s.writeVReg128 rd v).orFpsr f).advancePC).readVReg128 rd = v := by
  simp [CpuState.readVReg128, CpuState.writeVReg128, CpuState.orFpsr, CpuState.advancePC,
    VRegFile.read, VRegFile.write]

theorem readVReg128_execFaddV4S {OsExt VmExt : Type} (rm rn rd : BitVec 5)
    (s : CpuState OsExt VmExt) :
    (execFaddV4S rm rn rd s).readVReg128 rd =
      (fpAdd32F (lane32 (s.readVReg128 rn) 3) (lane32 (s.readVReg128 rm) 3)).1 ++
      (fpAdd32F (lane32 (s.readVReg128 rn) 2) (lane32 (s.readVReg128 rm) 2)).1 ++
      (fpAdd32F (lane32 (s.readVReg128 rn) 1) (lane32 (s.readVReg128 rm) 1)).1 ++
      (fpAdd32F (lane32 (s.readVReg128 rn) 0) (lane32 (s.readVReg128 rm) 0)).1 :=
  readVReg128_write_orFpsr_advancePC _ _ _ _

/-- Vector `FADD .4S`: lane `e` of the destination is `fpAdd` of lanes `e` of the sources. -/
theorem execFaddV4S_lane {OsExt VmExt : Type} (rm rn rd : BitVec 5) (s : CpuState OsExt VmExt)
    (e : Nat) (he : e < 4) :
    lane32 ((execFaddV4S rm rn rd s).readVReg128 rd) e =
      (fpAdd fpFormat32 .RNE (lane32 (s.readVReg128 rn) e) (lane32 (s.readVReg128 rm) e)).1 := by
  rw [readVReg128_execFaddV4S]
  obtain ⟨h0, h1, h2, h3⟩ := lane32_append
    (fpAdd32F (lane32 (s.readVReg128 rn) 3) (lane32 (s.readVReg128 rm) 3)).1
    (fpAdd32F (lane32 (s.readVReg128 rn) 2) (lane32 (s.readVReg128 rm) 2)).1
    (fpAdd32F (lane32 (s.readVReg128 rn) 1) (lane32 (s.readVReg128 rm) 1)).1
    (fpAdd32F (lane32 (s.readVReg128 rn) 0) (lane32 (s.readVReg128 rm) 0)).1
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Vector `FADD .4S`: `FPSR` accumulates the flags of the four lane additions; `PC` advances. -/
theorem execFaddV4S_fpsr_pc {OsExt VmExt : Type} (rm rn rd : BitVec 5) (s : CpuState OsExt VmExt) :
    (execFaddV4S rm rn rd s).fpsr = s.fpsr |||
      ((fpAdd fpFormat32 .RNE (lane32 (s.readVReg128 rn) 0) (lane32 (s.readVReg128 rm) 0)).2 |||
       (fpAdd fpFormat32 .RNE (lane32 (s.readVReg128 rn) 1) (lane32 (s.readVReg128 rm) 1)).2 |||
       (fpAdd fpFormat32 .RNE (lane32 (s.readVReg128 rn) 2) (lane32 (s.readVReg128 rm) 2)).2 |||
       (fpAdd fpFormat32 .RNE (lane32 (s.readVReg128 rn) 3) (lane32 (s.readVReg128 rm) 3)).2) ∧
    (execFaddV4S rm rn rd s).pc = s.pc + 4#64 ∧
    (execFaddV4S rm rn rd s).status = s.status := by
  simp [execFaddV4S, fpAdd32F, CpuState.writeVReg128, CpuState.orFpsr, CpuState.advancePC]

/-! ## `FADDA .S`: ordered fold over the active elements -/

/-- One `FADDA` accumulation step on `(acc, flags)`. -/
def faddaStep (z : BitVec 2048) (p : BitVec 32 × BitVec 32) (e : Nat) : BitVec 32 × BitVec 32 :=
  let r := fpAdd32F p.1 (Sve.getZElem z e 32)
  (r.1, p.2 ||| r.2)

/-- `faddaLoop` is the left fold of `FPAdd` over the active element indices `e0, e0+1, …`, in
    increasing order. -/
theorem faddaLoop_eq_foldl (mask : BitVec 256) (z : BitVec 2048) (n e : Nat)
    (acc flags : BitVec 32) :
    faddaLoop mask z n e acc flags =
      ((List.range' e n).filter (fun k => Sve.activePredElem mask k 4)).foldl (faddaStep z)
        (acc, flags) := by
  induction n generalizing e acc flags with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons]
    unfold faddaLoop
    split <;> simp_all [faddaStep]

/-- `FADDA` with VL = 128 and all four `.S` elements active computes
    `(((acc + z0) + z1) + z2) + z3`, left to right, each `+` being `fpAdd fpFormat32 .RNE`. -/
theorem execFaddaS_allActive_vl128 {OsExt VmExt : Type} (pg : BitVec 3) (zm vdn : BitVec 5)
    (s : CpuState OsExt VmExt) (hvl : s.sve.vlLen = 0#4)
    (hact : ∀ e < 4, Sve.activePredElem (s.readPReg (pg.zeroExtend 4)) e 4 = true) :
    let z := s.readZReg zm
    let r := List.foldl (faddaStep z) (s.readVReg32 vdn, 0#32) [0, 1, 2, 3]
    execFaddaS pg zm vdn s = ((s.writeVReg32 vdn r.1).orFpsr r.2).advancePC := by
  intro z r
  have hl : SveElemSize.S32.lanes s.sve.vlBytes = 4 := by
    simp [SveElemSize.lanes, SveState.vlBytes, SveState.vlQuads, hvl, SveElemSize.bytes]
  have hf : (List.range' 0 4).filter
      (fun k => Sve.activePredElem (s.readPReg (pg.zeroExtend 4)) k 4) = [0, 1, 2, 3] := by
    simp [List.range', hact 0 (by omega), hact 1 (by omega), hact 2 (by omega),
      hact 3 (by omega)]
  simp only [execFaddaS, hl, faddaLoop_eq_foldl, hf]
  rfl

end FPLean.Trusted
