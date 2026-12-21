import FPLean.Skeleton.WitnessV2

/-! Build-time axiom gate for the walking skeleton v2 (same pattern as `Skeleton/AxiomCheck.lean`). -/

/--
info: 'FPLean.Skeleton.skeleton_sum_trusted_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_sum_trusted_v2

/--
info: 'FPLean.Skeleton.skeleton_sum_trusted_v2_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_sum_trusted_v2_gamma

/--
info: 'FPLean.Skeleton.skeleton_v1_of_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_v1_of_v2

/--
info: 'FPLean.Skeleton.skeleton_sum_trusted_via_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_sum_trusted_via_v2

/--
info: 'FPLean.Skeleton.v1_admissible_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.v1_admissible_empty

/--
info: 'FPLean.Skeleton.v2_nonvacuous_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.v2_nonvacuous_large

/--
info: 'FPLean.Skeleton.zeros_post_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.zeros_post_exact

/--
info: 'FPLean.Skeleton.skeleton_v2_nonvacuous_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Skeleton.skeleton_v2_nonvacuous_small
