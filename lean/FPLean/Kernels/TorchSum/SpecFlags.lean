-- STATUS: APPROVED (CP2, reports/decisions/2026-12-22-checkpoint2.md)
import FPLean.Kernels.TorchSum.Schedule
import FPLean.Kernels.TorchSum.SpecV2

/-!
# FPSR flags of a summation tree

Moved unchanged (same name, namespace and body) from `Spec.lean` at Checkpoint 2: the approved T1
statement `VisT1V2_SVE128` (`T1V2.lean`) is stated in terms of it.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

section Binary

open Arm64
open scoped Specs.Dsl

/-- OR of the FPSR exception flags of every addition of the tree, evaluated on `x`. -/
def SumTree.flags (x : ℕ → BitVec 32) : SumTree → BitVec 32
  | .zero => 0#32
  | .leaf _ => 0#32
  | .add l r => l.flags x ||| r.flags x ||| (fpAdd fpFormat32 .RNE (l.eval x) (r.eval x)).2

end Binary

end FPLean.TorchSum
