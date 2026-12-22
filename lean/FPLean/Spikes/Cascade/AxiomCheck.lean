import FPLean.Spikes.Cascade.Atoms
import FPLean.Spikes.Cascade.Proof

/-! Build-time axiom gate for Spike B (as `FPLean/Spikes/Body/AxiomCheck.lean`). -/

/--
info: 'FPLean.Spikes.Cascade.promoteStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Cascade.promoteStep

/--
info: 'FPLean.Spikes.Cascade.foldRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Cascade.foldRun

/--
info: 'FPLean.Spikes.Cascade.cascade_inv_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Cascade.cascade_inv_step

/--
info: 'FPLean.Spikes.Cascade.blocks_snoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Cascade.blocks_snoc

/--
info: 'FPLean.Spikes.Cascade.fadd_fold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Cascade.fadd_fold
