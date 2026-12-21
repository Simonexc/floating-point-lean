import FPLean.Spikes.Add.Proof
import FPLean.Spikes.Sum.Proof
import FPLean.Spikes.SumUnroll2.Proof
import FPLean.Spikes.SumN2.Proof

/-!
# Build-time axiom gate for the binary spikes

`lake exe axiom_audit` cannot currently import ProofLib-based modules (its `initSearchPath` +
`importModules` resolves `ProofLib.*` through a flat `LEAN_PATH`, but the `prooflib-core` and
`prooflib-arm64` packages each build part of the `ProofLib.*` namespace into their own directory).
Until that is fixed, this module pins the axiom closure of the top spike theorems: building it
(`lake build FPLean.Spikes.AxiomCheck`) fails if any of them gains an axiom.
-/

/--
info: 'FPLean.Spikes.Add.add_T1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Add.add_T1

/--
info: 'FPLean.Spikes.Sum.sum_T1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.Sum.sum_T1

/--
info: 'FPLean.Spikes.SumUnroll2.sumUnroll2_T1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SumUnroll2.sumUnroll2_T1

/--
info: 'FPLean.Spikes.SumN2.sumN2_T1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Spikes.SumN2.sumN2_T1
