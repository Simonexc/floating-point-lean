-- STATUS: PARTLY APPROVED (CP1; approved declarations in ci/approved_statements.txt)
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

/-! ## Binary-level contract v2 (Phase 2+), trusted vocabulary only

Binary: `vectorized_inner_sum<float, …>(char* data[2], int64 outer_stride, int64 out_stride,
int64 size0, int64 size1)` of the torch 2.16.0 aarch64 wheel (`kernels/torch_sum/wheel/`):
SVE128 `0x33dc3b0`, `0x5c4` bytes; DEFAULT `0x4fc2720`, `0x588` bytes.

Register and memory facts read from the disassembly (`vis_float_SVE128.s`; DEFAULT has the same shape):
* `x4 = size1`: `cmp x4, #0; b.gt` (signed) at entry, `cmp x16, x4; b.ne` closes the row loop after the
  store. With `x4 = 1` exactly one row is summed.
* `x0 = data`: `ldp x14, x17, [x0]` reads `out = data[0]`, `in = data[1]` (16 bytes, read only).
* `x1` (outer stride) and `x2` (out stride) are only added to the row pointers *after* the row's
  load/store (`add x9, x9, x1`, `add x8, x8, x1`, `add x14, x14, x2`) and never dereferenced when
  `x4 = 1`, so they are unconstrained.
* `x3 = size0 = n` is used with signed arithmetic (`cmp x3, #0; csel`/`asr` for `⌊n/32⌋`, `⌊n/4⌋`;
  `cmp x3, x5` signed); byte offsets up to `4n` are formed (`lsl x8, x7, #7` = `128·⌊n/32⌋`,
  `lsl x5, x0, #2`). `4 ≤ n < 2^61` keeps `n` positive as an `int64` and `4n < 2^63`. Some
  intermediates wrap (`lsr x13, x5, #1` with `x5 = ⌊n/4⌋ - 2 - 8⌊n/32⌋`, which is `-1` or `-2` when
  there is no vector-tail step), but the loop bound built from them (`add x5, x13, x9` at
  `0x33dc6d4`) is only used behind the guard `cmp x15, x19; b.le` (`0x33dc73c`). That this bound is
  sufficient is a Phase 2 proof obligation, not a proved fact.
* The store is `ldr s3, [x14]; … fadd s0, s3, s0; str s0, [x14]` (SVE128 `0x33dc7c0`-`0x33dc808`;
  DEFAULT `ldr s2, [x16]; … fadd s0, s2, s0; str s0, [x16]`, `0x4fc2afc`-`0x4fc2b48`): the kernel
  **accumulates** `*out ← *out + inner` (operand order `*out` first). The caller's `*out = +0` (`fill_(0)`, `SK:707`)
  is therefore not needed for safety; v2 takes any initial `o` and specifies `o + Σxᵢ`.
* Frame: SVE128 `stp x29, x30, [sp, #-0xb0]!` (176 bytes); DEFAULT `stp x29, x30, [sp, #-0xa0]!`
  (160 bytes). Leaf functions, no calls.

**Address-space realisability (S2).** `subroutineOkExt` includes AlphaProof Code's
`WellFormedEntry`, whose `UserVaMapped` puts every mapped byte below `2^48`. The `4n` input bytes are
mapped and (by the no-wrap condition) occupy `[in, in + 4n)`, so a satisfiable precondition has
`in + 4n ≤ 2^48`, so `n ≤ 2^46` (proved: `Proofs/RealisableV2.lean`, `visPre_input_below_2pow48`,
`visPre_n_le_2pow46`; `n < 2^46` once the disjoint output word is counted, not formalised). For larger
`n` the statement is vacuously true. The formal bound `visMaxN = 2^61` is the one justified by the
binary's signed arithmetic; the effective domain is `4 ≤ n < 2^46`. -/

section Binary

open Arm64
open scoped Specs.Dsl

/-- The cumulative exception bits a binary32 `FADD` (vector, scalar or `FADDA` element) can set with
`FPCR = 0`: `IOC | OFC | UFC | IXC` (`0x1D`). Not `DZC` (no division), not `IDC` (`FZ = 0`), and no
other FPSR bit (`QC`, AArch32 `NZCV`). -/
def fpsrExcMask : BitVec 32 := fpsrIOC ||| fpsrOFC ||| fpsrUFC ||| fpsrIXC

/-- **FPSR policy of the contract**: FPSR only gains cumulative exception bits among
`IOC, OFC, UFC, IXC`; nothing is cleared. (Which bits are set is versioned T1.) -/
def FpsrPost (s0 sf : State) : Prop :=
  ∃ f : BitVec 32, f &&& ~~~fpsrExcMask = 0#32 ∧ sf.fpsr = s0.fpsr ||| f

/-- Bound on `n` from the binary's signed arithmetic (see above). -/
def visMaxN : ℕ := 2 ^ 61

/-- Stack bytes used by the SVE128 binary (`stp x29, x30, [sp, #-0xb0]!` at `0x33dc3d0`). -/
def visStackSVE128 : ℕ := 176

/-- Stack bytes used by the DEFAULT binary (`stp x29, x30, [sp, #-0xa0]!` at `0x4fc2740`). -/
def visStackDEFAULT : ℕ := 160

/-- `code` is loaded at `entry`: each byte mapped `Perm.rx`, not lazily freed, with that value
(as v1). -/
def VisCodeAt (code : List (BitVec 8)) (entry : BitVec 64) (m : Memory) : Prop :=
  ∀ i (hi : i < code.length),
    m.perm (entry + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (entry + BitVec.ofNat 64 i) = false ∧
    m.read8 (entry + BitVec.ofNat 64 i) = code[i]

/-- Input bits as a function (`0` past the end; never read there). -/
def xsFun (xs : List (BitVec 32)) : ℕ → BitVec 32 := fun i => xs.getD i 0#32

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

/-- Contract exit predicate: the stored `r` satisfies `SumPost o n x r` (accuracy conditional on
admissibility, special values unconditional) and FPSR only gains justified exception bits. -/
def visContractPost (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  SumPost o xs.length (xsFun xs) r ∧ FpsrPost s0 sf

/-- **Binary contract v2, generic form**, for entry invariant `entryInv` and frame `stackNeed`:
for **every** input (no admissibility hypothesis here: NaN, `±∞` and overflowing inputs included),
every initial `*out = o` and every 4-aligned placement below `2^48`, the trusted judgment
`subroutineOkExt` holds: every execution over the extended ISA terminates (returns) without fault,
preserves `sp` and the AAPCS64 callee-saved registers, keeps the caller's frame `R`, and ends with
`visPost` (pointer array and input unchanged, frame returned, `*out = r` with `visContractPost`). -/
def VisContractWith (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (VisCodeAt code entry) entry
      (visSpec stackNeed xs o (visContractPost xs o)) entryInv

/-- Entry invariant of the SVE128 binary: SVE vector length 128 bits (`ZCR_EL1.LEN = 0`), required by
its scalar tail (`whilelo`/`ld1w`/`FADDA` stepping by 4). -/
def VL128 (s0 : State) : Prop := s0.sve.vlLen = 0

/-- **(b) SVE128 binary contract v2** (`code` = the `0x5c4` bytes at `0x33dc3b0`). -/
def VisContractV2_SVE128 (code : List (BitVec 8)) : Prop :=
  VisContractWith VL128 visStackSVE128 code

/-- **(b) DEFAULT binary contract v2** (`code` = the `0x588` bytes at `0x4fc2720`): no VL
requirement (NEON only). -/
def VisContractV2_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisContractWith (fun _ => True) visStackDEFAULT code

end Binary

end FPLean.TorchSum.V2
