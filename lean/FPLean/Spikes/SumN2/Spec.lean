-- STATUS: SUPERSEDED (by the trusted-form judgment Trusted/Judgment.lean; ProofLib-form spike, evidence only)
import ProofLib
import FPLean.Spikes.SumN2.Atoms
import FPLean.Spikes.Sum.Spec

/-!
# T1 statement for the unrolled `sum` variant (`kernels/spike_sum_n2/sum_n2.o`)

Identical contract to `FPLean.Spikes.Sum.SumT1` (same `sumSpec`, same IEEE model `sumModel`),
only the code atom differs: the claim is that the `-mcpu=neoverse-n2` binary (4-way unrolled
main loop with `ldp` pairs, plus a remainder loop) still computes the sequential left-to-right
binary32 sum.
-/

set_option autoImplicit false

namespace FPLean.Spikes.SumN2

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Spikes.Sum

def SumN2T1 : Prop :=
  ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64)
    (dq : Dfrac),
    AbiCallOk onExit (pl.atomAddr sumN2Atom.id) (CodeAtomLoaded sumN2Atom pl)
      (sumSpec xs x dq)

end FPLean.Spikes.SumN2
