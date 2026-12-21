import FPLean.Mutation.Run
import FPLean.Mutation.Model
import FPLean.Mutation.Trusted

/-! Build-time axiom gate for the mutation-smoke theorems. -/

/-- info: 'FPLean.Mutation.m1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m1_run
/-- info: 'FPLean.Mutation.m2_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m2_run
/-- info: 'FPLean.Mutation.m3_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m3_run
/-- info: 'FPLean.Mutation.m4_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m4_run
/-- info: 'FPLean.Mutation.orig_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.orig_run
/-- info: 'FPLean.Mutation.m1_not_accurate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m1_not_accurate
/-- info: 'FPLean.Mutation.m2_not_accurate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m2_not_accurate
/-- info: 'FPLean.Mutation.m4_not_accurate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m4_not_accurate
/-- info: 'FPLean.Mutation.m3_differs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m3_differs
/-- info: 'FPLean.Mutation.rev_wrong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.rev_wrong
/-- info: 'FPLean.Mutation.negZero_wrong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.negZero_wrong
/-- info: 'FPLean.Mutation.rev_accurate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.rev_accurate
/-- info: 'FPLean.Mutation.negZero_accurate_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.negZero_accurate_ce
/-- info: 'FPLean.Mutation.m1_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m1_kill
/-- info: 'FPLean.Mutation.m2_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m2_kill
/-- info: 'FPLean.Mutation.m3_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m3_kill
/-- info: 'FPLean.Mutation.m4_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.m4_kill
/-- info: 'FPLean.Mutation.rev_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.rev_kill
/-- info: 'FPLean.Mutation.negZero_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.negZero_kill
/-- info: 'FPLean.Mutation.t1ModelFor_sumModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.t1ModelFor_sumModel
/-- info: 'FPLean.Mutation.skeletonFor_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.skeletonFor_sum
/-- info: 'FPLean.Mutation.orig_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FPLean.Mutation.orig_trace
