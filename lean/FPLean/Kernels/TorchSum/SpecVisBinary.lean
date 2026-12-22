-- STATUS: APPROVED (CP2, reports/decisions/2026-12-22-checkpoint2.md)
import FPLean.Kernels.TorchSum.SpecV2

/-!
# Binary-level vocabulary of the approved T1 statement `VisT1V2_SVE128`

Moved unchanged (same names, namespace and bodies) from `SpecV2Binary.lean` at Checkpoint 2, so that
this file holds only approved declarations. The register, memory and frame facts behind these
definitions, read from the disassembly, are in the module text of `SpecV2Binary.lean`.
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2

open FPLean.Bridge FPLean.Lemmas

section Binary

open Arm64
open scoped Specs.Dsl

/-- Bound on `n` from the binary's signed arithmetic (see above). -/
def visMaxN : ℕ := 2 ^ 61

/-- Stack bytes used by the SVE128 binary (`stp x29, x30, [sp, #-0xb0]!` at `0x33dc3d0`). -/
def visStackSVE128 : ℕ := 176

/-- `code` is loaded at `entry`: each byte mapped `Perm.rx`, not lazily freed, with that value
(as v1). -/
def VisCodeAt (code : List (BitVec 8)) (entry : BitVec 64) (m : Memory) : Prop :=
  ∀ i (hi : i < code.length),
    m.perm (entry + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (entry + BitVec.ofNat 64 i) = false ∧
    m.read8 (entry + BitVec.ofNat 64 i) = code[i]

/-- Little-endian image of a binary32 array. -/
def floatBytes (xs : List (BitVec 32)) : List (BitVec 8) := xs.flatMap leBytes32

/-- Entry conditions (ghost value: `(dataP, inP, outP)`), for a frame of `stackNeed` bytes:
`x0 = dataP`, `x3 = n`, `x4 = 1`, `4 ≤ n < 2^61`, no wrap of the input range; `x1`, `x2`
unconstrained. Memory: the pointer array `[outP, inP]` and the input **read-only**, the output word
holding `o` read-write, `stackNeed` bytes below `sp` (any contents). -/
def visPre (stackNeed : ℕ) (xs : List (BitVec 32)) (o : BitVec 32)
    (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepConj
    (Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = a.1 ∧ s0.readReg64 .x3 = BitVec.ofNat 64 xs.length ∧
      s0.readReg64 .x4 = 1#64 ∧ 4 ≤ xs.length ∧ xs.length < visMaxN ∧
      a.2.1.toNat + 4 * xs.length ≤ 2 ^ 64))
    (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.1 (leBytes64 a.2.2 ++ leBytes64 a.2.1))
      (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.2.1 (floatBytes xs))
        (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytes a.2.2 (leBytes32 o))
          (Specs.Dsl.stackFrame s0 stackNeed))))

/-- Exit: pointer array and input unchanged, the frame returned (any contents), the output word
holds some `r` with `Q s0 sf r`. -/
def visPost (stackNeed : ℕ) (xs : List (BitVec 32)) (Q : State → State → BitVec 32 → Prop)
    (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 sf : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepExists fun r : BitVec 32 =>
    Specs.Dsl.SepProp.sepConj (Specs.Dsl.SepProp.pure (Q s0 sf r))
      (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.1 (leBytes64 a.2.2 ++ leBytes64 a.2.1))
        (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.2.1 (floatBytes xs))
          (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytes a.2.2 (leBytes32 r))
            (Specs.Dsl.stackFrame s0 stackNeed))))

/-- The spec with initial `*out = o` and exit predicate `Q`. -/
def visSpec (stackNeed : ℕ) (xs : List (BitVec 32)) (o : BitVec 32)
    (Q : State → State → BitVec 32 → Prop) : Specs.Dsl.Spec (BitVec 64 × BitVec 64 × BitVec 64) where
  pre := visPre stackNeed xs o
  post := visPost stackNeed xs Q

/-- Entry invariant of the SVE128 binary: SVE vector length 128 bits (`ZCR_EL1.LEN = 0`), required by
its scalar tail (`whilelo`/`ld1w`/`FADDA` stepping by 4). -/
def VL128 (s0 : State) : Prop := s0.sve.vlLen = 0

end Binary

end FPLean.TorchSum.V2
