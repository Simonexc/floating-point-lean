import FPLean.Spikes.Body.Atoms
import FPLean.Spikes.Body.Glue

/-! Build-time axiom gate for Spike A (as `FPLean/Spikes/SveTail/AxiomCheck.lean`). -/

/--
info: 'FPLean.Spikes.Body.bodyIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.bodyIter

/--
info: 'FPLean.Spikes.Body.bodyLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.bodyLoop

/--
info: 'FPLean.Spikes.Body.rowData_of_ptsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.rowData_of_ptsTo

/--
info: 'FPLean.Spikes.Body.loop_then_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.loop_then_segment

/--
info: 'FPLean.Spikes.Body.ofState_loopPost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.ofState_loopPost

/--
info: 'FPLean.Spikes.Body.bodyCode_of_codeAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.bodyCode_of_codeAt

/--
info: 'FPLean.Spikes.Body.fadd_accV' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.fadd_accV

/--
info: 'FPLean.Spikes.Body.body_flags' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Body.body_flags
