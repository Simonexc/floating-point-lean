import FPLean.Skeleton.Witness
import FPLean.Skeleton.AdequacyWitness

/-! Build-time axiom gate for the walking skeleton (see `FPLean/Spikes/AxiomCheck.lean` for why
`lake exe axiom_audit` cannot be used on ProofLib-based modules). -/

/--
info: 'FPLean.Skeleton.skeleton_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_sum

/--
info: 'FPLean.Skeleton.skeleton_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_nonvacuous

/--
info: 'FPLean.Skeleton.skeleton_wxs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_wxs

/--
info: 'FPLean.Skeleton.sum_T1_trusted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.sum_T1_trusted

/--
info: 'FPLean.Skeleton.skeleton_sum_trusted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_sum_trusted

/--
info: 'FPLean.Skeleton.skeleton_trusted_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_trusted_nonvacuous
