-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.SveTail.VlPreserve
import FPLean.Trusted.Proofs.ISAExt

/-!
# SVE predicate state across a restricted prefix (untrusted, proved)

Round-2 item S12 (`reports/reviews/2026-12-21-astra-round2.md`). An arbitrary segment cannot keep
`P0..P15` and `FFR`: an `SVC` havocs them (`evalSvcRel`), and SVE instructions write them. A
segment whose every executed instruction is in the **restricted class** below does keep them.

## The class (`RestrictedWord`, decided by `restrictedB`)

A fetched 32-bit word `w` is restricted when either

* the trusted extension claims it as vector `FADD .4S` (`decodeExt w = some (.faddV4S …)`), or
* the extension does not claim it, and AlphaProof's decoder either rejects it (the step then halts,
  `Step.halt_unmapped`) or decodes it to an instruction that is **not** an `.sve _` form and is
  **not** `SVC #0` (`.system false 0`).

Excluded are exactly: every SVE instruction (`Instr.sve`), `SVC #0`, and the extension's `FADDA`.
`restrictedB` is a `Bool` decision procedure for the class (`restrictedB_sound`), evaluated by `rfl`
on concrete words.

## Results

* `stepExt_sve_of_restricted`: one `StepExt` step from a state whose fetched word (if any) is
  restricted leaves `sve.pregs`, `sve.ffr` and `sve.vlLen` unchanged (hence every `readPReg i`).
* `RReachesExt`: demonic reachability (as `StepReachesExt`) in which every executed state fetches a
  restricted word. `RReachesExt.with_sve` strengthens it to a `StepReachesExt` whose final states
  carry the starting `P`, `FFR` and `VL`.
* `StepReachesExt.with_sve_of_restricted`: the same from a plain `StepReachesExt`, given that every
  reachable state that is not yet final fetches a restricted word.
* `rreach_base`, `rreach_faddV4S`: one-step rules for building `RReachesExt` on concrete code.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 FPLean.Trusted

variable {OsExt VmExt : Type}

/-! ## The restricted class -/

/-- A decoded AlphaProof instruction in the class: not SVE, not `SVC #0`. -/
def RestrictedInstr (i : Instr) : Prop := (∀ op, i ≠ .sve op) ∧ i ≠ .system false 0#16

/-- A fetched word in the class (see the module doc). -/
def RestrictedWord (w : BitVec 32) : Prop :=
  (∃ rm rn rd, decodeExt w = some (.faddV4S rm rn rd)) ∨
    (decodeExt w = none ∧ ∀ i, decode w = some i → RestrictedInstr i)

/-- Decision procedure on decoded instructions. -/
def restrictedInstrB : Instr → Bool
  | .sve _ => false
  | .system b imm => b || imm != 0#16
  | _ => true

/-- Decision procedure on words. -/
def restrictedB (w : BitVec 32) : Bool :=
  match decodeExt w with
  | some (.faddV4S _ _ _) => true
  | some (.faddaS _ _ _) => false
  | none =>
    match decode w with
    | none => true
    | some i => restrictedInstrB i

theorem restrictedInstrB_sound (i : Instr) (h : restrictedInstrB i = true) : RestrictedInstr i := by
  refine ⟨fun op he => ?_, fun he => ?_⟩
  · subst he; simp [restrictedInstrB] at h
  · subst he; simp [restrictedInstrB] at h

theorem restrictedB_sound (w : BitVec 32) (h : restrictedB w = true) : RestrictedWord w := by
  unfold restrictedB at h
  split at h
  · next rm rn rd hx => exact Or.inl ⟨rm, rn, rd, hx⟩
  · cases h
  · next hx =>
    refine Or.inr ⟨hx, fun i hi => ?_⟩
    rw [hi] at h
    exact restrictedInstrB_sound i h

/-- The state's fetched word, if any, is restricted. (No fetchable word: the step halts.) -/
def RestrictedAt (s : CpuState OsExt VmExt) : Prop :=
  ∀ w, fetchWord s.mem s.pc = some w → RestrictedWord w

/-! ## One step -/

/-- The SVE predicate state `P0..P15`, `FFR` and `VL`. -/
def SveP (t s : CpuState OsExt VmExt) : Prop :=
  t.sve.pregs = s.sve.pregs ∧ t.sve.ffr = s.sve.ffr ∧ t.sve.vlLen = s.sve.vlLen

theorem SveP.refl (s : CpuState OsExt VmExt) : SveP s s := ⟨rfl, rfl, rfl⟩

theorem SveP.trans {s t u : CpuState OsExt VmExt} (h1 : SveP u t) (h2 : SveP t s) : SveP u s :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- Equal `pregs` and `vlLen` give equal predicate reads (`readPReg` masks with `VL`). -/
theorem SveP.readPReg {s t : CpuState OsExt VmExt} (h : SveP t s) (i : BitVec 4) :
    t.readPReg i = s.readPReg i := by
  unfold CpuState.readPReg SveState.readPReg SveState.pMask SveState.plBits SveState.vlQuads
  rw [h.1, h.2.2]

theorem execInstPure_sveP_of_restricted [VmMeta VmExt] (i : Instr) (s : CpuState OsExt VmExt)
    (h : RestrictedInstr i) : SveP (execInstPure i s) s :=
  ⟨(execInstPure_pregs_of_not_sve i s h.1).1, (execInstPure_pregs_of_not_sve i s h.1).2,
    execInstPure_vlLen i s⟩

/-- **One step in the restricted class keeps `P0..P15`, `FFR` and `VL`.** -/
theorem stepExt_sve_of_restricted [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {s s' : CpuState OsExt VmExt} (h : StepExt prog s s') (hr : RestrictedAt s) : SveP s' s := by
  cases h with
  | base hno hstep =>
    cases hstep with
    | exec _ hf _ =>
      rw [fetchMem_eq_bind] at hf
      cases hw : fetchWord s.mem s.pc with
      | none => rw [hw] at hf; cases hf
      | some w =>
        rw [hw] at hf
        rcases hr w hw with ⟨_, _, _, hx⟩ | ⟨_, hi⟩
        · rw [hno w hw] at hx; cases hx
        · exact execInstPure_sveP_of_restricted _ s (hi _ hf)
    | exec_svc _ hf _ =>
      rw [fetchMem_eq_bind] at hf
      cases hw : fetchWord s.mem s.pc with
      | none => rw [hw] at hf; cases hf
      | some w =>
        rw [hw] at hf
        rcases hr w hw with ⟨_, _, _, hx⟩ | ⟨_, hi⟩
        · rw [hno w hw] at hx; cases hx
        · exact absurd rfl (hi _ hf).2
    | halt_unmapped _ _ => exact SveP.refl s
  | ext _ hf hd =>
    rcases hr _ hf with ⟨rm, rn, rd, hx⟩ | ⟨hx, _⟩
    · rw [hd] at hx; cases hx; exact SveP.refl s
    · rw [hd] at hx; cases hx

/-! ## Segments -/

/-- Demonic reachability over `StepExt` in which every state that takes a step fetches a word of
    the restricted class. -/
inductive RReachesExt [VmMeta VmExt] (prog : CpuProgram OsExt VmExt)
    (done : CpuState OsExt VmExt → Prop) : CpuState OsExt VmExt → Prop where
  | here {s : CpuState OsExt VmExt} (hdone : done s) : RReachesExt prog done s
  | step {s : CpuState OsExt VmExt}
      (hrun : s.status = .Running)
      (hres : RestrictedAt s)
      (hprog : ∃ s', StepExt prog s s')
      (hnext : ∀ s', StepExt prog s s' → RReachesExt prog done s') :
      RReachesExt prog done s

theorem RReachesExt.toStepReachesExt [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {done : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt} (h : RReachesExt prog done s) :
    StepReachesExt prog done s := by
  induction h with
  | here hd => exact StepReachesExt.here hd
  | step hrun _ hprog _ ih => exact StepReachesExt.step hrun hprog ih

/-- **A restricted segment keeps `P0..P15`, `FFR` and `VL`**: its final states carry the starting
    values. -/
theorem RReachesExt.with_sve [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {done : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt} (h : RReachesExt prog done s) :
    StepReachesExt prog (fun t => done t ∧ SveP t s) s := by
  induction h with
  | here hd => exact StepReachesExt.here ⟨hd, SveP.refl _⟩
  | @step s hrun hres hprog hnext ih =>
    refine StepReachesExt.step hrun hprog fun s' hs' => ?_
    have hp := stepExt_sve_of_restricted hs' hres
    have := ih s' hs'
    exact StepReachesExt.trans this fun t ⟨hd, ht⟩ => StepReachesExt.here ⟨hd, ht.trans hp⟩

/-- A plain `StepReachesExt` whose reachable, not-yet-final states all fetch restricted words is a
    restricted segment. -/
theorem RReachesExt.of_stepReachesExt [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {done : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt}
    (h : StepReachesExt prog done s)
    (hR : ∀ t, StepsExt prog s t → ¬ done t → RestrictedAt t) : RReachesExt prog done s := by
  induction h with
  | here hd => exact RReachesExt.here hd
  | @step s hrun hprog hnext ih =>
    by_cases hd : done s
    · exact RReachesExt.here hd
    · refine RReachesExt.step hrun (hR s (StepsExt.refl _) hd) hprog fun s' hs' => ?_
      exact ih s' hs' fun t ht hdt => hR t (StepsExt.step hs' ht) hdt

/-- **Lift to segments**: any `StepReachesExt` segment in which every executed instruction (every
    reachable state not yet in `done`) is in the restricted class also records the starting
    `P0..P15`, `FFR` and `VL` at its final states. -/
theorem StepReachesExt.with_sve_of_restricted [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {done : CpuState OsExt VmExt → Prop} {s : CpuState OsExt VmExt}
    (h : StepReachesExt prog done s)
    (hR : ∀ t, StepsExt prog s t → ¬ done t → RestrictedAt t) :
    StepReachesExt prog (fun t => done t ∧ SveP t s) s :=
  (RReachesExt.of_stepReachesExt h hR).with_sve

/-! ## One-step rules on concrete code -/

/-- One step on a restricted word that the extension does not claim (AlphaProof's `execInstPure`). -/
theorem rreach_base [VmMeta VmExt] {prog : CpuProgram OsExt VmExt} {Q : CpuState OsExt VmExt → Prop}
    {t : CpuState OsExt VmExt} {w : BitVec 32} {inst : Instr}
    (hrun : t.status = .Running) (hf : fetchWord t.mem t.pc = some w) (hd : decode w = some inst)
    (hx : decodeExt w = none) (hres : restrictedB w = true)
    (hk : RReachesExt prog Q (execInstPure inst t)) : RReachesExt prog Q t := by
  have hr := restrictedB_sound w hres
  have hns : inst ≠ .system false 0#16 := by
    rcases hr with ⟨_, _, _, h⟩ | ⟨_, hi⟩
    · rw [hx] at h; cases h
    · exact (hi inst hd).2
  have hno : NoExtAt t := fun w' hw' => by rw [hf] at hw'; cases hw'; exact hx
  have hfm : prog.fetchMem t.mem t.pc = some inst := by rw [fetchMem_eq_bind, hf]; exact hd
  refine RReachesExt.step hrun (fun w' hw' => by rw [hf] at hw'; cases hw'; exact hr)
    ⟨_, StepExt.base hno (Step.exec hrun hfm hns)⟩ ?_
  intro s' hs'
  have h := (stepExt_iff_step hno).1 hs'
  cases h with
  | exec _ hf' _ => rw [hfm] at hf'; cases hf'; exact hk
  | exec_svc _ hf' _ => rw [hfm] at hf'; cases hf'; exact absurd rfl hns
  | halt_unmapped _ hf' => rw [hfm] at hf'; cases hf'

/-- One vector `FADD .4S` step (trusted extension). -/
theorem rreach_faddV4S [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {Q : CpuState OsExt VmExt → Prop} {t : CpuState OsExt VmExt} {w : BitVec 32}
    {rm rn rd : BitVec 5} (hrun : t.status = .Running) (hf : fetchWord t.mem t.pc = some w)
    (hd : decodeExt w = some (.faddV4S rm rn rd))
    (hk : RReachesExt prog Q (execExt (.faddV4S rm rn rd) t)) : RReachesExt prog Q t := by
  refine RReachesExt.step hrun (fun w' hw' => by
      rw [hf] at hw'; cases hw'; exact Or.inl ⟨rm, rn, rd, hd⟩)
    ⟨_, StepExt.ext hrun hf hd⟩ ?_
  intro s' hs'
  rw [(stepExt_iff_of_ext hrun hf hd).1 hs']
  exact hk

end FPLean.Spikes.SveTail
