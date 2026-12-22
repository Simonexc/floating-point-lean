-- STATUS: PARTLY APPROVED (CP1; approved declarations in ci/approved_statements.txt)
import FPLean.Kernels.TorchSum.SpecV2_1

/-!
# Draft contract **v2.2** for `torch.sum` (owner option; v2 and v2.1 are unchanged)

A draft beside v2.1 (`SpecV2_1.lean`), written after the round-3 review
(`reports/reviews/2026-12-21-astra-round3.md`, S13). It keeps every v2.1 clause
(`SumPostV2_2 := SumPostV2_1 ∧ InfSignPost`), so v2.2 implies v2.1 and v2
(`Proofs/ContractV2_2.lean`: `sumPostV2_1_of_V2_2`, `torchSumContractV2_1_of_V2_2`,
`visContractV2_1_of_V2_2`).

Like v2 and v2.1, this file does not import the schedule model.

## What changes from v2.1: the sign of `∞` under a proved sufficient condition

v2.1 decides the sign of an infinite result in two cases: v2's clause 6 (the *whole* finite part
passes the no-overflow test) and clauses 7/8 (every finite input already has the infinity's sign).
Neither covers `o = +0`, `x = [+∞, maxFinite, -1, +0]`: the finite part fails the test at
`maxFinite`, and `-1` has the wrong sign, so v2.1 accepts `-∞` (`v2_1_allows_negInf_astra`), although
no partial sum can reach `-∞`: the negative finite inputs total `-1`.

v2.2 adds one clause (`InfSignPost`): if some input is the infinity `inf`, every input is finite or
equal to `inf` (no NaN, no opposite infinity), and the finite inputs **of the opposite sign** pass
the no-overflow test with the frozen budget,
`(1+u)^D(n) · (|opp o| + Σ|opp xᵢ|) < 2^128 - 2^103`, where `opp a` is `a` if `a` is finite with
the sign bit opposite to `inf`'s and `+0` otherwise (`oppFinPart`), then `r = inf`.

Why the condition suffices. The result can be `-∞` only if some addition of finite values
overflows downwards (`+∞` absorbs finite values, `+∞ + +∞ = +∞`, and no `-∞` or NaN is an input). RNE
rounding is monotone, so every partial sum of the finite values in a subtree is at least the same
tree evaluated on the negative inputs alone (positive inputs replaced by `+0`); the no-overflow test
on those negative inputs (the same sufficient test v2 uses for accuracy, with the same budget) says
that tree never overflows, so no partial sum reaches `-∞`. With one `+∞` input the result is not
finite, hence `+∞`. The test reads only the opposite-sign inputs, so large inputs of the infinity's
own sign never weaken it. It implies v2.1's clauses 6, 7 and 8 (the opposite-sign part is at most the
finite part; in clauses 7/8 it is all zeros); v2.2 still keeps them verbatim.

**Scope (corrected in round 4).** The test is **sufficient, not necessary**: it does not decide every
input on which opposite-sign overflow is impossible. Example (round-4 review): `o = +0`,
`x = [+∞, -maxFinite, +0, +0]`. The only opposite-sign input is `-maxFinite`, and no addition tree can
overflow downwards (the negative finite parts total `-maxFinite`), but the budget test fails
(`(1+u)^D(4) · maxFinite ≥ 2^128 - 2^103`, as in `v2_allows_negInf_maxFinite`), so v2.2 still accepts
`-∞` there (`v2_2_allows_negInf_negMax`). Requiring the sign of `∞` in all such cases would be a stronger, separate clause (owner
decision 1). The model-level theorems hold for every Neon-family variant (`Variant.IsNeonFamily`,
including `neonWheel`), and the general-`o` form (`accSum_sumPostV2_2`) for nonempty calls (`n ≠ 0`);
the model contract itself fixes `o = +0`.
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2_2

open FPLean.Bridge FPLean.Lemmas FPLean.TorchSum.V2

/-- The part of `a` of the sign opposite to the infinity `inf`: `a` if `a` is finite and its sign
bit differs from `inf`'s, else `+0`. (`-0` and `+0` contribute `0` either way.) -/
def oppFinPart (inf a : BitVec 32) : BitVec 32 :=
  if IsFinite32 a ∧ sign32 a ≠ sign32 inf then a else 0#32

/-- **Sign of `∞`, v2.2**: if some input is the infinity `inf`, every input is finite or `inf`,
and the opposite-sign finite parts satisfy the no-overflow condition
`(1+u)^D(n) · (|opp o| + Σ|opp xᵢ|) < 2^128 - 2^103`, then `r = inf`. -/
def InfSignPost (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  ∀ inf : BitVec 32, IsInf32 inf → AnyInput o n x (· = inf) →
    AllInputs o n x (fun a => IsFinite32 a ∨ a = inf) →
    (1 + u32) ^ refDepthD n *
        (|toReal32 (oppFinPart inf o)| + absSum n (fun i => oppFinPart inf (x i))) <
      ovfThreshold32 →
    r = inf

/-- **The pointwise post, v2.2**: the v2.1 post and the v2.2 sign-of-`∞` clause. -/
def SumPostV2_2 (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  V2_1.SumPostV2_1 o n x r ∧ InfSignPost o n x r

/-- **Model-level contract v2.2**: empty input gives `+0`, and every `(n, x)` satisfies
`SumPostV2_2 (+0) n x (f n x)`. -/
def TorchSumContractV2_2 (f : ℕ → (ℕ → BitVec 32) → BitVec 32) : Prop :=
  (∀ x : ℕ → BitVec 32, f 0 x = 0#32) ∧ ∀ (n : ℕ) (x : ℕ → BitVec 32), SumPostV2_2 0#32 n x (f n x)

/-! ## Round-3 example (S13) -/

/-- `[+∞, maxFinite, -1, +0]` (`maxFinite = 0x7F7FFFFF`, `-1 = 0xBF800000`). -/
def astraX : ℕ → BitVec 32 := xsFun [posInf32, 0x7F7FFFFF#32, 0xBF800000#32, 0#32]

/-! ## Binary-level contract v2.2 (same shape as v2 and v2.1; FPSR policy of v2.1) -/

section Binary

open Arm64

/-- Contract exit predicate, v2.2. -/
def visContractPost (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  SumPostV2_2 o xs.length (xsFun xs) r ∧ V2_1.FpsrPost s0 sf

/-- **Binary contract v2.2, generic form**: v2's `VisContractWith` with the v2.2 exit predicate. -/
def VisContractWith (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (VisCodeAt code entry) entry
      (visSpec stackNeed xs o (visContractPost xs o)) entryInv

/-- SVE128 binary contract v2.2. -/
def VisContractV2_2_SVE128 (code : List (BitVec 8)) : Prop :=
  VisContractWith VL128 visStackSVE128 code

/-- DEFAULT binary contract v2.2. -/
def VisContractV2_2_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisContractWith (fun _ => True) visStackDEFAULT code

end Binary

end FPLean.TorchSum.V2_2
