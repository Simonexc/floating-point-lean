-- STATUS: PROPOSED (not approved)
import FPLean.Kernels.TorchSum.Spec
import FPLean.Kernels.TorchSum.SpecV2
import FPLean.Kernels.TorchSum.SpecV2_2Binary

/-!
# Versioned T1 statement (v2 shape) for the inner binary `vectorized_inner_sum<float>`

The bit-exact layer that goes with contract v2 (`SpecV2.lean`). It is **versioned**: it names the
current schedule model (`Schedule.lean`, `Variant.neonWheel`) and so changes when the model changes.
NaN payload selection and the exact set of raised FPSR flags live here only.

Differences from v1's `VisT1` (`Spec.lean`): the initial `*out` is any `o` (the binary accumulates,
see `SpecV2.lean`), the result is `o ⊕ inner` instead of `+0 ⊕ inner`, the flags include those of that
last addition, the frame size is per binary, and DEFAULT has no VL requirement. The pre/post shapes
are v2's (`V2.visSpec`). `Proofs/ContractV2.lean` proves `VisT1V2With ei sn code → V2.VisContractWith
ei sn code`: the binary contract v2 follows from this T1 statement and the model proofs alone.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge AsmCore Arm64

/-- The tree of the call's inner sum (`final_acc`): `row_sum` for `n < lanes`, else
`vectorized_inner_sum`. For `n ≠ 0`, `schedule v n = add zero (innerTree v n)`. -/
def innerTree (v : Variant) (n : ℕ) : SumTree :=
  if n < v.lanes then rowSum n else vecInnerSum v n

/-- Model of one call with initial `*out = o`: `o ⊕ inner` (`fadd s0, s_out, s0`, `*out` first). -/
def accSum (v : Variant) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) : BitVec 32 :=
  add32 o ((innerTree v n).eval x)

/-- The FPSR exception bits of one call: those of every addition of the inner tree and of the final
`o ⊕ inner`. -/
def accFlags (v : Variant) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) : BitVec 32 :=
  (innerTree v n).flags x ||| (fpAdd fpFormat32 .RNE o ((innerTree v n).eval x)).2

section Binary

/-- T1 exit predicate (v2 shape): bit-exact result `o ⊕ inner` of the `neonWheel` model and
`FPSR = FPSR₀ ||| accFlags`. -/
def visT1PostV2 (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  r = accSum .neonWheel o xs.length (V2.xsFun xs) ∧
    sf.fpsr = s0.fpsr ||| accFlags .neonWheel o xs.length (V2.xsFun xs)

/-- **T1 (v2 shape), generic form** for entry invariant `entryInv` and frame `stackNeed`. -/
def VisT1V2With (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (V2.VisCodeAt code entry) entry
      (V2.visSpec stackNeed xs o (visT1PostV2 xs o)) entryInv

/-- T1 for the SVE128 binary (VL = 128, 176-byte frame). -/
def VisT1V2_SVE128 (code : List (BitVec 8)) : Prop := VisT1V2With V2.VL128 V2.visStackSVE128 code

/-- T1 for the DEFAULT binary (no VL requirement, 160-byte frame). -/
def VisT1V2_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisT1V2With (fun _ => True) V2.visStackDEFAULT code

end Binary

end FPLean.TorchSum
