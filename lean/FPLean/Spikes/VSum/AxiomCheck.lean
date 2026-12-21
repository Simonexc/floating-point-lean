import FPLean.Spikes.VSum.Proof

/-! Build-time axiom gate for the `vsum` spike (as `FPLean/Skeleton/AxiomCheck.lean`). -/

/--
info: 'FPLean.Spikes.VSum.vsum_T1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.VSum.vsum_T1
