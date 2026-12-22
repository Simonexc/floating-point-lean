import FPLean.Spikes.Integration.Judgment
import FPLean.Spikes.Integration.Shape
import FPLean.Spikes.Integration.Open
import FPLean.Spikes.Integration.Atoms

/-! Build-time axiom gate for the integration-skeleton spike (as `FPLean/Spikes/Cascade/AxiomCheck.lean`). -/

/--
info: 'FPLean.Spikes.Integration.skeleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.skeleton

/--
info: 'FPLean.Spikes.Integration.core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.core

/--
info: 'FPLean.Spikes.Integration.rmain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.rmain_eq

/--
info: 'FPLean.Spikes.Integration.body_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.body_field

/--
info: 'FPLean.Spikes.Integration.prom_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.prom_field

/--
info: 'FPLean.Spikes.Integration.skeleton_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.skeleton_open

/--
info: 'FPLean.Spikes.Integration.outer_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.outer_iter

/--
info: 'FPLean.Spikes.Integration.entry_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.entry_field

/--
info: 'FPLean.Spikes.Integration.reload_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.reload_field

/--
info: 'FPLean.Spikes.Integration.count_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.count_field

/--
info: 'FPLean.Spikes.Integration.gmain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.gmain_eq

/--
info: 'FPLean.Spikes.Integration.innerTree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.innerTree_eq

/--
info: 'FPLean.Spikes.Integration.noTail_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.noTail_field

/--
info: 'FPLean.Spikes.Integration.epi_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.epi_field

/--
info: 'FPLean.Spikes.Integration.comb1_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Integration.comb1_field
