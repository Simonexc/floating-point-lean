-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Arm64.Trusted.ISA.Float
import AsmCore.Pure.Bytes

/-!
# IEEE reference model for the `sum` spikes (part of the proposed T1 statements)

Kept free of ProofLib so the executable sanity check (`tests/spikes/SumModel.lean`) runs these
exact definitions against `qemu-aarch64`.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Sum

open AsmCore Arm64

/-- One step of the sequential sum: new accumulator and accumulated FPSR flags. -/
def sumStep (acc : BitVec 32 × BitVec 32) (x : BitVec 32) : BitVec 32 × BitVec 32 :=
  let r := fpAdd fpFormat32 .RNE acc.1 x
  (r.1, acc.2 ||| r.2)

/-- IEEE binary32 RNE left-to-right sum from `+0` (`0x00000000`). -/
def sumModel (xs : List (BitVec 32)) : BitVec 32 :=
  xs.foldl (fun s x => (fpAdd fpFormat32 .RNE s x).1) 0#32

/-- OR of the FPSR exception flags raised along `sumModel xs`. -/
def sumFlags (xs : List (BitVec 32)) : BitVec 32 :=
  (xs.foldl sumStep (0#32, 0#32)).2

/-- Little-endian memory image of a binary32 array. -/
def floatBytes (xs : List (BitVec 32)) : List (BitVec 8) :=
  xs.flatMap leBytes32

end FPLean.Spikes.Sum
