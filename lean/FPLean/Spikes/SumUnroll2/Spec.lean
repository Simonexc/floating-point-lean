-- STATUS: SUPERSEDED (by the trusted-form judgment Trusted/Judgment.lean; ProofLib-form spike, evidence only)
import ProofLib
import FPLean.Spikes.SumUnroll2.Atoms
import FPLean.Spikes.Sum.Spec

/-!
# T1 statement for the unrolled `sum` variant (`kernels/spike_sum_unroll2/sum_unroll2.o`)

Identical contract to `FPLean.Spikes.Sum.SumT1` (same `sumSpec`, same IEEE model `sumModel`),
only the code atom differs: the claim is that the 2-way unrolled binary still computes the
sequential left-to-right binary32 sum.
-/

set_option autoImplicit false

namespace FPLean.Spikes.SumUnroll2

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Spikes.Sum

def SumUnroll2T1 : Prop :=
  ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64)
    (dq : Dfrac),
    AbiCallOk onExit (pl.atomAddr sumUnroll2Atom.id) (CodeAtomLoaded sumUnroll2Atom pl)
      (sumSpec xs x dq)

end FPLean.Spikes.SumUnroll2
