-- STATUS: SUPERSEDED (by Kernels/TorchSum/SpecV2_2.lean, contract v2.2)
import FPLean.Kernels.TorchSum.SpecV2_1

/-!
# Model-level contracts v2 and v2.1, superseded by v2.2

Moved unchanged (same names, namespaces and bodies) from `SpecV2.lean` and `SpecV2_1.lean` at
Checkpoint 1, when the owner approved contract v2.2 (`SpecV2_2.lean`;
`reports/decisions/2026-12-22-checkpoint1.md`, decision 1). v2's `SumPost` is still the exit predicate
of the proposed v2 binary statements (`SpecV2Binary.lean`).
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2

open FPLean.Bridge FPLean.Lemmas

/-- **Special values** (unconditional):
1. all of `o, x₀, …` signed zeros ⇒ `r` is a zero, and `r = +0` if `o = +0` (for `torch.sum`:
   `+0` for every all-signed-zero input, any `n`, mixed signs included);
2. some NaN among them ⇒ `r` is a **quiet** NaN;
3. `r` is never a signalling NaN;
4. some `±∞` or NaN among them ⇒ `r` is not finite;
5. both a `+∞` and a `-∞` among them ⇒ `r` is a quiet NaN;
6. **sign of `∞`**: if some input is the infinity `inf`, every input is finite or equal to `inf`
   (no NaN, no opposite infinity), and the finite parts satisfy the no-overflow condition
   `(1+u)^D(n) · (|fin o| + Σ|fin xᵢ|) < 2^128 - 2^103`, then `r = inf`. -/
def SpecialPost (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  (AllInputs o n x IsZero32 → IsZero32 r ∧ (sign32 o = false → r = 0#32)) ∧
  (AnyInput o n x IsNaN32 → IsQNaN32 r) ∧
  (IsNaN32 r → IsQNaN32 r) ∧
  (AnyInput o n x (fun a => ¬ IsFinite32 a) → ¬ IsFinite32 r) ∧
  (AnyInput o n x (· = posInf32) → AnyInput o n x (· = negInf32) → IsQNaN32 r) ∧
  (∀ inf : BitVec 32, IsInf32 inf → AnyInput o n x (· = inf) →
    AllInputs o n x (fun a => IsFinite32 a ∨ a = inf) →
    (1 + u32) ^ refDepthD n * (|toReal32 (finPart o)| + absSum n (fun i => finPart (x i))) <
      ovfThreshold32 →
    r = inf)

/-- **The pointwise post.** Accuracy with the frozen budget `refDepthD n` (power form; γ form) and
with Astra's `refDepthBound n`, all conditional on admissibility; special values unconditional.
(The `refDepthBound` clause has a *stronger* admissibility hypothesis, since
`refDepthD n ≤ refDepthBound n`, and a looser bound; it is a corollary kept from v1.) -/
def SumPost (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  AccuracyPost (refDepthD n) o n x r ∧ GammaPost (refDepthD n) o n x r ∧
    AccuracyPost (refDepthBound n) o n x r ∧ SpecialPost o n x r

/-! ## Model-level contract v2 -/

/-- **Model-level contract v2** for a function `f n x` meant to compute `torch.sum` of
`x 0, …, x (n-1)`: empty input gives `+0` (`result.zero_()`), and every `(n, x)` satisfies
`SumPost (+0) n x (f n x)`. No schedule structure is part of it (B4); the schedule's coverage and
depth certificate are theorems in `Proofs/ContractV2.lean`. -/
def TorchSumContractV2 (f : ℕ → (ℕ → BitVec 32) → BitVec 32) : Prop :=
  (∀ x : ℕ → BitVec 32, f 0 x = 0#32) ∧ ∀ (n : ℕ) (x : ℕ → BitVec 32), SumPost 0#32 n x (f n x)

end FPLean.TorchSum.V2

namespace FPLean.TorchSum.V2_1

open FPLean.Bridge FPLean.Lemmas FPLean.TorchSum.V2

/-- **Model-level contract v2.1**: empty input gives `+0`, and every `(n, x)` satisfies
`SumPostV2_1 (+0) n x (f n x)`. -/
def TorchSumContractV2_1 (f : ℕ → (ℕ → BitVec 32) → BitVec 32) : Prop :=
  (∀ x : ℕ → BitVec 32, f 0 x = 0#32) ∧ ∀ (n : ℕ) (x : ℕ → BitVec 32), SumPostV2_1 0#32 n x (f n x)

end FPLean.TorchSum.V2_1
