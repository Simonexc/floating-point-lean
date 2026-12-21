import FPLean.Spikes.SveTail.Atoms
import FPLean.Spikes.SveTail.Reentry

/-! Build-time axiom gate for the SVE-state spike (as `FPLean/Spikes/VSum/AxiomCheck.lean`). -/

/--
info: 'FPLean.Spikes.SveTail.StepReachesExt.with_vlLen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SveTail.StepReachesExt.with_vlLen

/--
info: 'FPLean.Spikes.SveTail.sveTailBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SveTail.sveTailBlock

/--
info: 'FPLean.Spikes.SveTail.segment_then_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SveTail.segment_then_tail

/--
info: 'FPLean.Spikes.SveTail.tail_then_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SveTail.tail_then_segment

/--
info: 'FPLean.Spikes.SveTail.tailPre_of_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SveTail.tailPre_of_ground
