-- STATUS: EVIDENCE (not an approved statement)
import ProofLib
import FPLean.Trusted.Proofs.ISAExt
import FPLean.Trusted.Proofs.ISAExtDecode
import FPLean.Spikes.VSum.Atoms

/-!
# Glue: ProofLib segments + trusted extension steps → `StepReachesExt` (untrusted, proved)

Generic lemmas (reusable for any binary with extension instructions), then their `vsum` instances.

* `stepReachesExt_of_stepReaches_running`: an AlphaProof `StepReaches` whose target states are all
  `.Running` is a `StepReachesExt`, with **no** side condition: on a word claimed by the extension
  every AlphaProof step ends in a non-running state (`base_step_not_running`), so such a derivation
  can never pass through a claimed word.
* `groundHoldsAt_congr`: ProofLib's ground satisfaction `GroundHoldsAt s h P` depends on `s` only
  through memory, OS state, `TPIDR_EL0` and the exclusive-monitor log, none of which an extension
  instruction touches.
* `GroundHoldsAt.wellFormed`: the VA-mapping and signal invariants needed to restart ProofLib's
  adequacy are part of `GroundHoldsAt`.
-/

set_option autoImplicit false

namespace FPLean.Spikes.VSum

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Trusted

/-! ## Generic -/

theorem stepReachesExt_of_stepReaches_running {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    {s : CpuState OsExt VmExt} (h : StepReaches prog done s)
    (hdone : ∀ t, done t → t.status = .Running) : StepReachesExt prog done s := by
  induction h with
  | here hd => exact StepReachesExt.here hd
  | @step s hrun hprog hnext ih =>
    have hno : NoExtAt s := by
      intro w hw
      cases hd : decodeExt w with
      | none => rfl
      | some i =>
        exfalso
        obtain ⟨s', hs'⟩ := hprog
        have hnr := base_step_not_running hw hd hs'
        cases hnext s' hs' with
        | here hd' => exact hnr (hdone _ hd')
        | step hrun' _ _ => exact hnr hrun'
    refine StepReachesExt.step hrun ?_ ?_
    · obtain ⟨s', h'⟩ := hprog
      exact ⟨s', StepExt.base hno h'⟩
    · intro s' h'
      exact ih s' ((stepExt_iff_step hno).1 h')

theorem groundHoldsAt_congr {s s' : State} {h : GroundHeap} {P : SepProp}
    (hmem : s'.mem = s.mem) (hos : s'.os = s.os) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hex : s'.exclFails = s.exclFails) (hp : GroundHoldsAt s h P) : GroundHoldsAt s' h P := by
  unfold GroundHoldsAt CoreGeneric.GroundHoldsAt GroundHoldsAtRawCore at *
  obtain ⟨f, g, hv, hva, hsig, hregs, hrel, heq, hP⟩ := hp
  have hrel' : MachineRelPropCore arm64LinuxCpuView s' f := by
    have := (machineRelPropCore_iff_linux arm64LinuxCpuView s f).1 hrel
    refine (machineRelPropCore_iff_linux arm64LinuxCpuView s' f).2 ?_
    obtain ⟨_, h2, h3, h4⟩ := this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hregs]; trivial
    · simpa [arm64LinuxCpuView, htp] using h2
    · simpa [arm64LinuxCpuView, hex] using h3
    · simpa [arm64LinuxCpuView, hmem, hos] using h4
  have hva' : UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit (arm64LinuxCpuView.stateMem s') := by
    simpa [arm64LinuxCpuView, hmem] using hva
  have hsig' : SigStateInvCore (arm64LinuxCpuView.stateOs s') := by
    simpa [arm64LinuxCpuView, hos] using hsig
  refine ⟨f, g, hv, hva', hsig', hregs, hrel', ?_, hP⟩
  simpa [arm64LinuxCpuView, hmem] using heq

/-- The fetched word at a 4-byte-aligned in-range offset of loaded code is the little-endian code
    word there. -/
theorem fetchWord_of_codeAt {code : List (BitVec 8)} {entry : BitVec 64} {m : Memory} (k : Nat)
    (h4 : entry.toNat % 4 = 0) (hlen : 4 * k + 4 ≤ code.length)
    (hnw : entry.toNat + code.length ≤ 2 ^ 64) (hc : CodeAt code entry m) :
    fetchWord m (entry + BitVec.ofNat 64 (4 * k)) = some (word32OfBytesLE code (4 * k)) := by
  have hk : 4 * k < 2 ^ 64 := by omega
  have ha : ∀ j, j < 4 →
      entry + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j = entry + BitVec.ofNat 64 (4 * k + j) := by
    intro j hj
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc : (entry + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
    have hlt : entry.toNat + 4 * k < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hlt]
    omega
  have hx : ∀ j, j < 4 → (m.perm (entry + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j)).x = true := by
    intro j hj
    rw [ha j hj, (hc (4 * k + j) (by omega)).1]
    rfl
  have hr : ∀ j, j < 4 → m.read8 (entry + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) =
      code.getD (4 * k + j) 0#8 := by
    intro j hj
    rw [ha j hj, (hc (4 * k + j) (by omega)).2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have hcan : m.canExec (entry + BitVec.ofNat 64 (4 * k)) 4 = true := by
    have h0 := hx 0 (by omega); have h1 := hx 1 (by omega)
    have h2 := hx 2 (by omega); have h3 := hx 3 (by omega)
    simp only [Mem.canExec, Mem.allPerm, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h0
    · simpa [BitVec.add_assoc] using h1
    · simpa [BitVec.add_assoc] using h2
    · simpa [BitVec.add_assoc] using h3
  unfold fetchWord
  rw [ite_eq_right_iff.mpr (fun h => absurd hpc h), hcan]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  unfold Mem.read32 word32OfBytesLE
  have e0 := hr 0 (by omega); have e1 := hr 1 (by omega)
  have e2 := hr 2 (by omega); have e3 := hr 3 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3]

/-- The vector `FADD` result and flags, as functions of the two source values. -/
def faddV4SResult (a b : BitVec 128) : BitVec 128 :=
  (fpAdd32F (lane32 a 3) (lane32 b 3)).1 ++ (fpAdd32F (lane32 a 2) (lane32 b 2)).1 ++
    (fpAdd32F (lane32 a 1) (lane32 b 1)).1 ++ (fpAdd32F (lane32 a 0) (lane32 b 0)).1

def faddV4SFlags (a b : BitVec 128) : BitVec 32 :=
  (fpAdd32F (lane32 a 0) (lane32 b 0)).2 ||| (fpAdd32F (lane32 a 1) (lane32 b 1)).2 |||
    (fpAdd32F (lane32 a 2) (lane32 b 2)).2 ||| (fpAdd32F (lane32 a 3) (lane32 b 3)).2

/-- `fadd v0.4s, v0.4s, v1.4s` on ProofLib's register view: only `v0` and `fpsr` change. -/
theorem ofState_execFaddV4S_100 (s : State) :
    MachineRegs.ofState (execFaddV4S 1#5 0#5 0#5 s) =
      { MachineRegs.ofState s with
        fpsr := (MachineRegs.ofState s).fpsr |||
          faddV4SFlags (MachineRegs.ofState s).simd.v0 (MachineRegs.ofState s).simd.v1
        simd := { (MachineRegs.ofState s).simd with
          v0 := faddV4SResult (MachineRegs.ofState s).simd.v0 (MachineRegs.ofState s).simd.v1 } } := by
  rfl

theorem execFaddV4S_frame (rm rn rd : BitVec 5) (s : State) :
    (execFaddV4S rm rn rd s).mem = s.mem ∧ (execFaddV4S rm rn rd s).os = s.os ∧
    (execFaddV4S rm rn rd s).tpidrEl0 = s.tpidrEl0 ∧
    (execFaddV4S rm rn rd s).exclFails = s.exclFails ∧
    (execFaddV4S rm rn rd s).status = s.status ∧ (execFaddV4S rm rn rd s).pc = s.pc + 4#64 := by
  simp [execFaddV4S, CpuState.writeVReg128, CpuState.orFpsr, CpuState.advancePC]

/-- ProofLib's ground satisfaction carries the VA-mapping and signal invariants of the state. -/
theorem groundHoldsAt_wf {s : State} {h : GroundHeap} {P : SepProp} (hp : GroundHoldsAt s h P) :
    UserVaMappedMem s.mem ∧ SigStateInvState s := by
  unfold GroundHoldsAt CoreGeneric.GroundHoldsAt GroundHoldsAtRawCore at hp
  obtain ⟨_, _, _, hva, hsig, _⟩ := hp
  exact ⟨hva, hsig⟩

end FPLean.Spikes.VSum
