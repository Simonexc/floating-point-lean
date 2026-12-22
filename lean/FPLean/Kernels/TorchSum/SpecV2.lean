-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Specs.Dsl
import FPLean.Trusted.Judgment
import FPLean.Lemmas.SumTree

/-!
# Proposed contract **v2** for the flagship: `torch.sum` of a contiguous 1-D float32 tensor (AArch64)

Second version of `Kernels/TorchSum/Spec.lean` (v1), written after the Astra Checkpoint 1 review
(`reports/reviews/2026-12-21-astra-checkpoint1.md`, items B4, S2, S3, N3) and the Fable Phase 1
review. v1 is kept beside it (its statements unchanged; its file only lost the `subroutineOkExt`
definition, now in `Trusted/Judgment.lean`, and one docstring was narrowed). Prose, the v1 → v2 table and the open questions:
`reports/phase1/contract_v2.md`.

**This file does not import the schedule model** (`Kernels/TorchSum/Schedule.lean`), directly or
transitively. Its import closure is Mathlib, AlphaProof Code's `Specs.Dsl`/ISA, the trusted judgment
(`Trusted/Judgment.lean`, `Trusted/ISAExt.lean`), the bridge definitions (`Bridge/SpecFAdd32.lean`) and
the L2 constants (`Lemmas/SumTree.lean`). Everything the accuracy budget depends on is defined here
(B4). A schedule is related to the contract only by theorems in `Proofs/ContractV2.lean`
(certification: `(schedule v n).depth ≤ refDepthD n`, and the contract itself for `torchSum v`).

## What v2 says (summary)

* **Model level** (`TorchSumContractV2 f`, about any function `f n x` computing the sum of
  `x 0, …, x (n-1)`): `f 0 x = +0`; for every `n` and `x` the pointwise post `SumPost (+0) n x (f n x)`.
* **Binary level** (`VisContractV2_SVE128 code`, `VisContractV2_DEFAULT code`): for *every* valid call
  (no admissibility hypothesis outside the judgment, S3) the code terminates without fault, returns to
  the caller with the AAPCS64 callee-saved state, gives back the frame, leaves the pointer array and
  input unchanged and stores `r` with `SumPost o n x r` (`o` = the initial `*out`), and changes FPSR
  only by setting cumulative exception bits among `IOC, OFC, UFC, IXC` (`FpsrPost`).
* `SumPost o n x r` = accuracy **under admissibility, as an implication inside the post**
  (power form with the frozen budget `refDepthD n`; γ form as a conditional corollary; the looser
  Astra-bound form) ∧ special values (`SpecialPost`): signed zeros, quiet NaN, non-finite,
  `+∞` with `-∞`, the sign of `∞` under a sufficient no-overflow condition on the finite part.
* Not in v2 (kept in the versioned T1 layer, `Kernels/TorchSum/T1V2.lean`): which NaN payload is
  returned, and exactly which flags are raised.
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2

open FPLean.Bridge FPLean.Lemmas

/-! ## The frozen reference accuracy budget (B4)

Copied, as functions of `n` only, from the closed form in `reports/phase0/l1_model.md` §3 and the
PyTorch source constants (`SK:380-383`: `num_levels = 4`, `level_power = max(4, CeilLog2(m) / 4)`;
`cpu/utils.h:137-143`: `CeilLog2`). They are definitions of this file and do not change when the
schedule model changes. `Proofs/ContractV2.lean` proves they agree with v1's `depthD`/`depthBound`
(today; `refDepthD_eq_depthD`) and that the current schedule's depth is within `refDepthD`. -/

/-- `CeilLog2` of the reference: `1` for `x ≤ 2`, else `bit_width (x - 1)`. -/
def refCeilLog2 (x : ℕ) : ℕ := if x ≤ 2 then 1 else Nat.log2 (x - 1) + 1

/-- Reference `level_power` for `m` cascade rows: `max 4 (CeilLog2 m / 4)`. -/
def refLevelPower (m : ℕ) : ℕ := max 4 (refCeilLog2 m / 4)

/-- Depth of a cascade level holding `c > 0` promotions of a level of depth `k·S` (else empty). -/
def refLvlDepth (k S c : ℕ) : ℕ := if c = 0 then 0 else k * S + c

/-- Reference depth of the cascade on `m` rows: with `S = 2^lp`, `b = ⌊m/S⌋` full blocks and
`q = m mod S` leftover rows, level `j` holds `b₁ = b mod S`, `b₂ = ⌊b/S⌋ mod S`, `b₃ = ⌊b/S²⌋`
promotions; then three level merges. -/
def refCascadeDepth (m : ℕ) : ℕ :=
  max (max (max (m % 2 ^ refLevelPower m)
    (refLvlDepth 1 (2 ^ refLevelPower m) (m / 2 ^ refLevelPower m % 2 ^ refLevelPower m)) + 1)
    (refLvlDepth 2 (2 ^ refLevelPower m) (m / 2 ^ refLevelPower m / 2 ^ refLevelPower m % 2 ^ refLevelPower m)) + 1)
    (refLvlDepth 3 (2 ^ refLevelPower m) (m / 2 ^ refLevelPower m / 2 ^ refLevelPower m / 2 ^ refLevelPower m)) + 1

/-- **The frozen accuracy budget `D(n)`**: `0` for `n = 0`; `n + 7` for `0 < n < 4`; else, with
`m = ⌊n/32⌋` cascade rows, `t = ⌊(⌊n/4⌋ - 8m)/2⌋` vector-tail steps and `s = n - 4(8m + 2t)` scalar-tail
elements, `max(s, refCascadeDepth m + t + 3) + 9`. It counts every addition on a root path, including
the additions of the `+0.0f` accumulator starts and of `*out` (one more than the depth of the inner
sum). -/
def refDepthD (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n < 4 then n + 7 else
    max (n - (n / 32 * 8 + (n / 4 - n / 32 * 8) / 2 * 2) * 4)
      (refCascadeDepth (n / 32) + (n / 4 - n / 32 * 8) / 2 + 3) + 9

/-- Astra's simpler budget `3·B + ⌊m/B³⌋ + 18`, `m = ⌊n/32⌋`, `B = 2^refLevelPower m`
(`refDepthD n ≤ refDepthBound n` is proved). -/
def refDepthBound (n : ℕ) : ℕ :=
  3 * 2 ^ refLevelPower (n / 32) + n / 32 / 2 ^ (3 * refLevelPower (n / 32)) + 18

/-! ## Real-number quantities and input classes -/

/-- `Σ_{i<n} toReal32 xᵢ`. -/
noncomputable def realSum (n : ℕ) (x : ℕ → BitVec 32) : ℝ :=
  ∑ i ∈ Finset.range n, toReal32 (x i)

/-- `Σ_{i<n} |toReal32 xᵢ|`. -/
noncomputable def absSum (n : ℕ) (x : ℕ → BitVec 32) : ℝ :=
  ∑ i ∈ Finset.range n, |toReal32 (x i)|

/-- `y` if finite, else `+0` (the finite part of an input). -/
def finPart (y : BitVec 32) : BitVec 32 := if IsFinite32 y then y else 0#32

/-- `+∞` and `-∞`. -/
def posInf32 : BitVec 32 := 0x7F800000#32
def negInf32 : BitVec 32 := 0xFF800000#32

/-- Some value among the initial accumulator `o` and `x 0, …, x (n-1)` satisfies `P`. -/
def AnyInput (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (P : BitVec 32 → Prop) : Prop :=
  P o ∨ ∃ i < n, P (x i)

/-- Every value among `o` and `x 0, …, x (n-1)` satisfies `P`. -/
def AllInputs (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (P : BitVec 32 → Prop) : Prop :=
  P o ∧ ∀ i < n, P (x i)

/-- Admissible for the budget `h`: `o` and every `xᵢ` finite, and the sufficient no-overflow condition
`(1+u)^h · (|o| + Σ|xᵢ|) < 2^128 - 2^103` (over ℝ). For `o = +0` this is v1's `AdmissibleFor h n x`. -/
def AdmissibleFor (h : ℕ) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) : Prop :=
  AllInputs o n x IsFinite32 ∧ (1 + u32) ^ h * (|toReal32 o| + absSum n x) < ovfThreshold32

/-! ## The pointwise post `SumPost o n x r`

`r` is the computed value of `o + x 0 + … + x (n-1)` (`o` the initial accumulator: `+0` for
`torch.sum`, the initial `*out` for the inner binary). -/

/-- **Accuracy, power form, budget `h`** (conditional): admissible ⇒ `r` finite and
`|r - (o + Σxᵢ)| ≤ ((1+u)^h - 1)·(|o| + Σ|xᵢ|)`. -/
def AccuracyPost (h : ℕ) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  AdmissibleFor h o n x →
    IsFinite32 r ∧
      |toReal32 r - (toReal32 o + realSum n x)| ≤ ((1 + u32) ^ h - 1) * (|toReal32 o| + absSum n x)

/-- **Accuracy, γ form** (conditional corollary): admissible and `h·u < 1` ⇒
`|r - (o + Σxᵢ)| ≤ γ_h·(|o| + Σ|xᵢ|)`. -/
def GammaPost (h : ℕ) (o : BitVec 32) (n : ℕ) (x : ℕ → BitVec 32) (r : BitVec 32) : Prop :=
  AdmissibleFor h o n x → (h : ℝ) * u32 < 1 →
    |toReal32 r - (toReal32 o + realSum n x)| ≤ gamma32 h * (|toReal32 o| + absSum n x)

/-! ## Input lists as functions

(The binary-level part of v2 is in `SpecV2Binary.lean`; v2's `SpecialPost`, `SumPost` and
`TorchSumContractV2`, superseded by v2.2, are in `SpecV2Superseded.lean`. Both were moved there
unchanged at Checkpoint 1.) -/

section Binary

open Arm64
open scoped Specs.Dsl

/-- Input bits as a function (`0` past the end; never read there). -/
def xsFun (xs : List (BitVec 32)) : ℕ → BitVec 32 := fun i => xs.getD i 0#32

end Binary

end FPLean.TorchSum.V2
