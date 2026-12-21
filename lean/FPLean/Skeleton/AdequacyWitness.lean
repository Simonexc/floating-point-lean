import FPLean.Skeleton.ConcreteRun
import FPLean.Skeleton.Witness

/-!
# Non-vacuity of the trusted-vocabulary skeleton (`SkeletonSumTrusted`)

The concrete Linux machine state `mkState sumCodeBytes wxs` (`Skeleton/ConcreteRun.lean`): the 28
code bytes of `sum` mapped `r-x` at `0x1000`, the witness array `wxs` (`n = 3`, two inexact
roundings) mapped `rw-` at `0x2000`, `x0 = 0x2000`, `x1 = 3`, `x30 = 0x4001`, `sp = 0x10000`,
`pc = 0x1000`, nothing else mapped. It satisfies every hypothesis of `Specs.Dsl.subroutine_ok`
(`AapcsEntry`, `WellFormedEntry`, `CodeAt`, `s0.mem ⊨ pre ∗ emp`), so `skeleton_sum_trusted`
yields `StepReaches` from it, hence an actual finite `Arm64.Steps Program.pureMem` run to a state
that has returned (`pc = 0x4001`, `sp` restored, `.Running`) with `v0 = zeroExtend 128 r`,
`r` finite and within `γ₂ · Σ|xᵢ|` of `Σ xᵢ`. The run itself is also evaluated in the kernel:
15 steps, result `0x3F800002` (`wxs_trace`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Skeleton

open Arm64 Arm64.Process FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

theorem stepReaches_exists {done : State → Prop} {s₀ : State}
    (h : StepReaches Program.pureMem done s₀) :
    ∃ sf : State, Steps Program.pureMem s₀ sf ∧ done sf := by
  induction h with
  | here hdone => exact ⟨_, Steps.refl _, hdone⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hs'⟩ := hprog
    obtain ⟨sf, hsteps, hdone⟩ := ih s' hs'
    exact ⟨sf, Steps.step hs' hsteps, hdone⟩

theorem entry_ok_1000 : EntryOk 0x1000#64 := ⟨by decide, by decide⟩

/-- **Non-vacuity of `SkeletonSumTrusted`.** All hypotheses of `subroutine_ok` hold at a concrete
state (input `wxs`, `n = 3`), and there is an actual finite `Arm64.Steps` run from it that returns
with an accurate result. -/
theorem skeleton_trusted_nonvacuous :
    Specs.Dsl.AapcsEntry (mkState sumCodeBytes wxs) 0x1000#64 ∧
    Specs.Dsl.WellFormedEntry (mkState sumCodeBytes wxs) ∧
    CodeAt sumCodeBytes 0x1000#64 (mkState sumCodeBytes wxs).mem ∧
    Specs.Dsl.SepProp.Satisfies
      (Specs.Dsl.SepProp.sepConj (sumPre wxs 0x2000#64 (mkState sumCodeBytes wxs)) Specs.Dsl.emp)
      (mkState sumCodeBytes wxs).mem ∧
    ∃ sf : State, Steps Program.pureMem (mkState sumCodeBytes wxs) sf ∧
      Specs.Dsl.Returned (mkState sumCodeBytes wxs) sf ∧ sf.pc = 0x4001#64 ∧
      sumRealPost wxs (mkState sumCodeBytes wxs) sf := by
  have hc : sumCodeBytes.length ≤ 4096 := by decide
  have hd : (floatBytes wxs).length ≤ 4096 := by decide
  have hreach := skeleton_sum_trusted wxs 0x1000#64 wxs_admissible entry_ok_1000 0x2000#64
    Specs.Dsl.emp _ (mkState_aapcs _ _) (mkState_wf _ _ hc hd) (mkMem_code _ _ hc)
    (mkState_pre _ _ hc hd)
  obtain ⟨sf, hsteps, hout⟩ := stepReaches_exists hreach
  obtain ⟨hret, hQ⟩ := outcome_returned hout
  exact ⟨mkState_aapcs _ _, mkState_wf _ _ hc hd, mkMem_code _ _ hc, mkState_pre _ _ hc hd,
    sf, hsteps, hret, hret.1, hQ⟩

/-- The same run, evaluated in the kernel with the trusted `execInstPure`: 15 steps, returns to the
sentinel with `s0 = 0x3F800002` (`= sumModel wxs`). -/
theorem wxs_trace : runOk 0x4001#64 15 (mkState sumCodeBytes wxs) = true ∧
    Program.pureMem.fetchMem (runN 15 (mkState sumCodeBytes wxs)).mem
      (runN 15 (mkState sumCodeBytes wxs)).pc = none ∧
    (runN 15 (mkState sumCodeBytes wxs)).pc = 0x4001#64 ∧
    (runN 15 (mkState sumCodeBytes wxs)).readVReg128 0#5 = (0x3F800002#32).zeroExtend 128 := by
  decide +kernel

end FPLean.Skeleton
