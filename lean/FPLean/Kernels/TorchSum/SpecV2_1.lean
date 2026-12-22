-- STATUS: PARTLY APPROVED (CP1; approved declarations in ci/approved_statements.txt)
import FPLean.Kernels.TorchSum.SpecV2

/-!
# Draft contract **v2.1** for `torch.sum` (owner options; v2 is unchanged)

A draft beside contract v2 (`SpecV2.lean`), written for the owner to choose from after the round-2
reviews (`reports/reviews/2026-12-21-astra-round2.md` S9, `…-fable-round2-independent.md` N-6). It
reuses v2's vocabulary (budget, admissibility, accuracy clauses, binary pre/post shapes) and changes
only the special-value clauses and the FPSR mask. Every v2.1 post implies the v2 post
(`Proofs/ContractV2_1.lean`: `sumPost_of_V2_1`, `torchSumContractV2_of_V2_1`,
`visContractV2_of_V2_1`), so choosing v2.1 never weakens v2.

Like v2, this file does not import the schedule model.

## What changes from v2

1. **Signed zeros.** v2: all of `o, x₀, …` signed zeros ⇒ `r` is a zero, and `r = +0` if `o = +0`.
   v2.1: all signed zeros ⇒ `r = +0`, whatever the sign of `o`.
   Why it is true of the binary (and model): `final_acc` starts as `+0` (`movi v2.2s, #0` at SVE128
   `0x33dc78c`/`0x33dc8d4`; `movi v1.2s, #0` at DEFAULT `0x4fc2ad4`), and every later addition of the
   inner sum (`FADDA` scalar tail, the eight horizontal additions) has the running `final_acc` as one
   operand. Under RNE `(+0) + (±0) = (±0) + (+0) = +0`, so `inner = +0` on all-signed-zero input, and
   the last addition `*out + inner` is `(±0) + (+0) = +0`. (The binary could return `-0` only if some
   addition on the root path had two `-0` operands, which needs a path from the root that avoids every
   `+0` accumulator start; the code has none.)
2. **Sign of `∞`, by the signs of the finite inputs.** v2's clause 6 needs the no-overflow test on
   the finite parts, so for `[+∞, maxFinite, 0, 0]` it allows `-∞`. v2.1 keeps clause 6 and adds:
   some input is `+∞`, and every input is `+∞` or a finite value `≥ 0` (so: no NaN, no `-∞`, no
   negative finite value; `-0` is allowed) ⇒ `r = +∞`; symmetrically for `-∞` with finite values
   `≤ 0`. Reason: a sum of values that are `≥ 0` or `+∞` stays `≥ 0` or `+∞` under RNE (rounding keeps
   the sign of the exact sum, and an overflow of a non-negative sum is `+∞`), and `+∞ + y = +∞` for
   every such `y`. So no subtree can produce `-∞` or NaN, and since one input is `+∞` the result is
   not finite, hence `+∞`.
   *Not taken (stronger; believed true when v2.1 was drafted, unproved here; v2.2, `SpecV2_2.lean`, states it and proves it at the model level):* "the negative finite parts cannot overflow:
   `(1+u)^D · Σ|negative finite parts| < 2^128 - 2^103`" also forces `+∞`; its proof needs
   monotonicity of RNE addition in each operand, which is not formalised here. Clause 7 already
   decides `[+∞, maxFinite, 0, 0]`; the stronger form would also decide inputs that mix `+∞`,
   large positives and small negatives.
3. **FPSR mask `IOC | OFC | IXC` (`0x15`; corrected in round 4, earlier text wrongly said `0x19`).** v2 allows `IOC, OFC, UFC, IXC` (`0x1D`). Binary32
   addition with `FPCR = 0` never sets `UFC`: AlphaProof Code's `roundDyadic` sets `UFC` only for a
   tiny *and* inexact result, and an addition whose rounded result is tiny is exact (both operands
   are multiples of `2^-149`, and `addFiniteDyadic` passes the exact sum when it can be tiny). Proved
   on the implementation: `Proofs/SpecialV2_1.lean`, `fpAdd32_noUFC`.

The accuracy clauses are v2's, unchanged.
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2_1

open FPLean.Bridge FPLean.Lemmas FPLean.TorchSum.V2

/-- **Special values, v2.1** (unconditional):
1. all of `o, x₀, …` signed zeros ⇒ `r = +0` (any sign of `o`);
2. some NaN among them ⇒ `r` is a quiet NaN;
3. `r` is never a signalling NaN;
4. some `±∞` or NaN among them ⇒ `r` is not finite;
5. both a `+∞` and a `-∞` among them ⇒ `r` is a quiet NaN;
6. v2's sign-of-`∞` clause (no-overflow test on the finite parts), unchanged;
7. some `+∞`, and every input is `+∞` or finite with value `≥ 0` ⇒ `r = +∞`;
8. some `-∞`, and every input is `-∞` or finite with value `≤ 0` ⇒ `r = -∞`. -/
def SpecialPostV2_1 (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  (AllInputs o n x IsZero32 → r = 0#32) ∧
  (AnyInput o n x IsNaN32 → IsQNaN32 r) ∧
  (IsNaN32 r → IsQNaN32 r) ∧
  (AnyInput o n x (fun a => ¬ IsFinite32 a) → ¬ IsFinite32 r) ∧
  (AnyInput o n x (· = posInf32) → AnyInput o n x (· = negInf32) → IsQNaN32 r) ∧
  (∀ inf : BitVec 32, IsInf32 inf → AnyInput o n x (· = inf) →
    AllInputs o n x (fun a => IsFinite32 a ∨ a = inf) →
    (1 + u32) ^ refDepthD n * (|toReal32 (finPart o)| + absSum n (fun i => finPart (x i))) <
      ovfThreshold32 →
    r = inf) ∧
  (AnyInput o n x (· = posInf32) →
    AllInputs o n x (fun a => a = posInf32 ∨ (IsFinite32 a ∧ 0 ≤ toReal32 a)) → r = posInf32) ∧
  (AnyInput o n x (· = negInf32) →
    AllInputs o n x (fun a => a = negInf32 ∨ (IsFinite32 a ∧ toReal32 a ≤ 0)) → r = negInf32)

/-- **The pointwise post, v2.1**: v2's accuracy clauses (frozen budget `refDepthD n`, power and γ
forms; `refDepthBound n`), all conditional on admissibility, and the v2.1 special values. -/
def SumPostV2_1 (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  AccuracyPost (refDepthD n) o n x r ∧ GammaPost (refDepthD n) o n x r ∧
    AccuracyPost (refDepthBound n) o n x r ∧ SpecialPostV2_1 o n x r

/-- **Model-level contract v2.1**: empty input gives `+0`, and every `(n, x)` satisfies
`SumPostV2_1 (+0) n x (f n x)`. -/
def TorchSumContractV2_1 (f : ℕ → (ℕ → BitVec 32) → BitVec 32) : Prop :=
  (∀ x : ℕ → BitVec 32, f 0 x = 0#32) ∧ ∀ (n : ℕ) (x : ℕ → BitVec 32), SumPostV2_1 0#32 n x (f n x)

/-! ## Binary-level contract v2.1 (same shape as v2) -/

section Binary

open Arm64

/-- The cumulative exception bits a binary32 `FADD` can set with `FPCR = 0`, without `UFC`:
`IOC | OFC | IXC` (`0x15`). -/
def fpsrExcMask : BitVec 32 := fpsrIOC ||| fpsrOFC ||| fpsrIXC

/-- **FPSR policy, v2.1**: FPSR only gains cumulative exception bits among `IOC, OFC, IXC`. -/
def FpsrPost (s0 sf : State) : Prop :=
  ∃ f : BitVec 32, f &&& ~~~fpsrExcMask = 0#32 ∧ sf.fpsr = s0.fpsr ||| f

/-- Contract exit predicate, v2.1. -/
def visContractPost (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  SumPostV2_1 o xs.length (xsFun xs) r ∧ FpsrPost s0 sf

/-- **Binary contract v2.1, generic form**: v2's `VisContractWith` with the v2.1 exit predicate. -/
def VisContractWith (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (VisCodeAt code entry) entry
      (visSpec stackNeed xs o (visContractPost xs o)) entryInv

/-- SVE128 binary contract v2.1. -/
def VisContractV2_1_SVE128 (code : List (BitVec 8)) : Prop :=
  VisContractWith VL128 visStackSVE128 code

/-- DEFAULT binary contract v2.1. -/
def VisContractV2_1_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisContractWith (fun _ => True) visStackDEFAULT code

end Binary

end FPLean.TorchSum.V2_1
