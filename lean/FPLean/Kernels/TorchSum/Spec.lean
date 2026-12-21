-- STATUS: PROPOSED (not approved)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Specs.Dsl
import FPLean.Trusted.ISAExt
import FPLean.Kernels.TorchSum.Schedule
import FPLean.Lemmas.SumTree

/-!
# Proposed contract for the flagship: `torch.sum` of a contiguous 1-D float32 tensor (AArch64)

For owner approval at Checkpoint 1. Prose version and tables: `reports/phase1/contract.md`.
Proofs of part (a): `Kernels/TorchSum/Proofs/*.lean`. Part (b) is a statement shape for Phase 2+.

## Scope (documentation; formal where marked)

* `torch.sum(x)` with `x` a contiguous 1-D float32 tensor of length `n`, reduced to one value;
  torch 2.16.0 aarch64 wheel (`git_version 3136e671…`), `libtorch_cpu.so`.
* One thread (`torch.set_num_threads(1)`, or `n < 32768`): `parallel_reduce` → `serial_for_each`
  makes exactly one call `loop(data, strides, n, 1)`. Trusted dispatch fact (not proved).
* CPU capability **SVE128** (what N2/Graviton4/Grace select) with **VL = 128** (formal in (b):
  `s0.sve.vlLen = 0`), or DEFAULT under `ATEN_CPU_CAPABILITY=default`. Both run
  `vectorized_inner_sum<float>` (4 lanes, `ilp_factor = 8`, `tail_ilp_factor = 2`) with the
  operand order `Variant.neonWheel`, which matched both wheel binaries bit for bit (NaN payloads
  included) on 1 045 293 hardware cases. Formal: (a) is proved for every `Variant.IsNeonFamily`
  variant, in particular `neonWheel` (and `neon`); (b) names `neonWheel`.
  `n < 4` runs the glue callback's `row_sum` (a different function; covered by (a), not by (b)).
* `FPCR = 0` (round to nearest even, `FZ = 0`, `DN = 0`). Formal: every addition is AlphaProof's
  `fpAdd fpFormat32 .RNE`, which is the `FPCR = 0` semantics; AlphaProof's state has no `FPCR`
  field (the trusted ISA model fixes it).
* The output is pre-filled with `+0.0f` before the loop (`SK:707`); for `n = 0` the result is
  `+0.0f` (`result.zero_()`). In (b) the caller's `*out = +0.0f` is a precondition.
* `TensorIterator` dispatch and the PyTorch Python/C++ call path are trusted, not proved.

## (a) Model-level contract (about `torchSum`/`schedule`; proved)

With `u = 2^-24` and `D(n) = depthD n` (closed form below; `depthD n ≤ depthBound n`, Astra's
`3B + ⌊m/B³⌋ + 18`, also proved):

* **Real sum.** `s = Σ_{i<n} toReal32 xᵢ`, `A = Σ_{i<n} |toReal32 xᵢ|`.
* **Admissible inputs** (`Admissible`): every `xᵢ`, `i < n`, finite, and
  `(1+u)^D(n) · A < 2^128 - 2^103` (no overflow, a condition over ℝ). No bound on `n` at this level.
* **Accuracy** (`TorchSum_Accuracy`): the result `ŝ` is finite and
  `|ŝ - s| ≤ ((1+u)^D(n) - 1) · A`; if moreover `D(n)·u < 1` (`TorchSum_AccuracyGamma`),
  `|ŝ - s| ≤ γ_{D(n)} · A`, `γ_h = h·u/(1-h·u)`. `TorchSum_AccuracyAstra`: the same with Astra's
  `depthBound n` (weaker admissibility, looser bound).
* **Structure** (`Schedule_Coverage`, `Schedule_Depth`): every input is added exactly once, and the
  addition depth is at most `D(n)`.
* **Special values** (`TorchSum_Special`), exactly what the model does: `n = 0` gives `+0.0f`; any
  NaN input gives a NaN; any non-finite input gives a non-finite result; a `+∞` and a `-∞` input give
  a NaN. (The NaN payload is not part of the contract; it depends on operand order.)

## (b) Binary-level statement shape (Phase 2+), trusted vocabulary only

`VisT1 code` (bit-exact refinement, the versioned layer) and `VisContract code` (the frozen
real-number contract) for the code bytes `code` of the wheel's `vectorized_inner_sum<float>`
(SVE128: `0x5c4` bytes at `0x33dc3b0`; DEFAULT: `0x588` at `0x4fc2720`), stated with
`subroutineOkExt`: AlphaProof's `Specs.Dsl.subroutine_ok` with the transition relation replaced by
the trusted extension `FPLean.Trusted.StepReachesExt` (vector `FADD .4S`, SVE `FADDA`).
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open FPLean.Bridge FPLean.Lemmas

/-! ## The accuracy budget -/

/-- Astra's simple bound `3·B + ⌊m/B³⌋ + 18` with `m = ⌊n/32⌋`, `B = 2^lp`, `lp = levelPower m`
(exactly the source's `level_power` for `size_ilp = m`). A corollary form of the budget:
`depthD n ≤ depthBound n` (proved). For `n < 4` this is `66`. -/
def depthBound (n : ℕ) : ℕ :=
  3 * 2 ^ levelPower (n / 32) + n / 32 / 2 ^ (3 * levelPower (n / 32)) + 18

/-- Depth of a cascade level holding `c > 0` promotions of a level of depth `k·S` (else empty). -/
def lvlDepth (k S c : ℕ) : ℕ := if c = 0 then 0 else k * S + c

/-- Depth of the cascade output (`multi_row_sum` on `m` rows): with `S = 2^lp`, `b = ⌊m/S⌋` full
blocks, `q = m mod S` leftover rows, level `j` holds `b_j` promotions
(`b₁ = b mod S`, `b₂ = ⌊b/S⌋ mod S`, `b₃ = ⌊b/S²⌋`); then three level merges. -/
def cascadeDepth (m : ℕ) : ℕ :=
  max (max (max (m % 2 ^ levelPower m) (lvlDepth 1 (2 ^ levelPower m) (m / 2 ^ levelPower m % 2 ^ levelPower m)) + 1)
    (lvlDepth 2 (2 ^ levelPower m) (m / 2 ^ levelPower m / 2 ^ levelPower m % 2 ^ levelPower m)) + 1)
    (lvlDepth 3 (2 ^ levelPower m) (m / 2 ^ levelPower m / 2 ^ levelPower m / 2 ^ levelPower m)) + 1

/-- **The closed-form depth `D(n)`** (`reports/phase0/l1_model.md` §3): `0` for `n = 0`, `n + 7` for
`n < 4`, else with `m = ⌊n/32⌋`, `t = ⌊(⌊n/4⌋ - 8m)/2⌋` vector-tail steps and
`s = n - 4(8m + 2t)` scalar-tail elements: `max(s, cascadeDepth m + t + 3) + 9`
(`+3` fold, `+8` horizontal, `+1` store). Proved `≥ depth` (`Proofs/Depth.lean`); measured equal to
the model's depth for every `n ≤ 5000` and sampled larger `n`. -/
def depthD (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n < 4 then n + 7 else
    max (n - (n / 32 * 8 + (n / 4 - n / 32 * 8) / 2 * 2) * 4)
      (cascadeDepth (n / 32) + (n / 4 - n / 32 * 8) / 2 + 3) + 9

/-- The exact real sum `Σ_{i<n} toReal32 xᵢ`. -/
noncomputable def realSum (n : ℕ) (x : ℕ → BitVec 32) : ℝ :=
  ∑ i ∈ Finset.range n, toReal32 (x i)

/-- `Σ_{i<n} |toReal32 xᵢ|`. -/
noncomputable def absSum (n : ℕ) (x : ℕ → BitVec 32) : ℝ :=
  ∑ i ∈ Finset.range n, |toReal32 (x i)|

/-- Admissible inputs for the budget `h`: all finite, and no intermediate sum can overflow
(sufficient condition over ℝ). -/
def AdmissibleFor (h n : ℕ) (x : ℕ → BitVec 32) : Prop :=
  (∀ i < n, IsFinite32 (x i)) ∧ (1 + u32) ^ h * absSum n x < ovfThreshold32

/-- Admissible inputs (budget `D(n)`). -/
def Admissible (n : ℕ) (x : ℕ → BitVec 32) : Prop := AdmissibleFor (depthD n) n x

/-- The variants covered: 4 lanes, `ilp_factor = 8`, `tail_ilp_factor = 2` (any operand order).
`Variant.neon` and `Variant.neonWheel` are such. -/
def Variant.IsNeonFamily (v : Variant) : Prop := v.lanes = 4 ∧ v.ilp = 8 ∧ v.tailIlp = 2

/-! ## (a) Model-level statements -/

/-- Every input position `0 … n-1` is read exactly once. -/
def Schedule_Coverage (v : Variant) : Prop :=
  ∀ n : ℕ, (schedule v n).leaves.Perm (List.range n)

/-- The addition depth of the schedule is at most `D(n)`. -/
def Schedule_Depth (v : Variant) : Prop :=
  ∀ n : ℕ, (schedule v n).depth ≤ depthD n

/-- **Accuracy.** Admissible inputs: finite result, `|ŝ - s| ≤ ((1+u)^D(n) - 1)·Σ|xᵢ|`. -/
def TorchSum_Accuracy (v : Variant) : Prop :=
  ∀ (n : ℕ) (x : ℕ → BitVec 32), Admissible n x →
    IsFinite32 (torchSum v n x) ∧
      |toReal32 (torchSum v n x) - realSum n x| ≤ ((1 + u32) ^ depthD n - 1) * absSum n x

/-- **Accuracy, γ form.** Admissible inputs and `D(n)·u < 1`: `|ŝ - s| ≤ γ_{D(n)}·Σ|xᵢ|`. -/
def TorchSum_AccuracyGamma (v : Variant) : Prop :=
  ∀ (n : ℕ) (x : ℕ → BitVec 32), Admissible n x → (depthD n : ℝ) * u32 < 1 →
    |toReal32 (torchSum v n x) - realSum n x| ≤ gamma32 (depthD n) * absSum n x

/-- **Accuracy with Astra's bound** `3B + ⌊m/B³⌋ + 18` (a corollary: weaker hypothesis, looser bound). -/
def TorchSum_AccuracyAstra (v : Variant) : Prop :=
  ∀ (n : ℕ) (x : ℕ → BitVec 32), AdmissibleFor (depthBound n) n x →
    IsFinite32 (torchSum v n x) ∧
      |toReal32 (torchSum v n x) - realSum n x| ≤ ((1 + u32) ^ depthBound n - 1) * absSum n x

/-- `+∞` (`0x7F800000`) and `-∞` (`0xFF800000`). -/
def posInf32 : BitVec 32 := 0x7F800000#32
def negInf32 : BitVec 32 := 0xFF800000#32

/-- **Special values.** Empty input gives `+0.0f`; a NaN input gives a NaN; a non-finite input gives
a non-finite result; inputs `+∞` and `-∞` together give a NaN. -/
def TorchSum_Special (v : Variant) : Prop :=
  (∀ x : ℕ → BitVec 32, torchSum v 0 x = 0#32) ∧
  (∀ (n : ℕ) (x : ℕ → BitVec 32), (∃ i < n, IsNaN32 (x i)) → IsNaN32 (torchSum v n x)) ∧
  (∀ (n : ℕ) (x : ℕ → BitVec 32), (∃ i < n, ¬ IsFinite32 (x i)) → ¬ IsFinite32 (torchSum v n x)) ∧
  (∀ (n : ℕ) (x : ℕ → BitVec 32), (∃ i < n, x i = posInf32) → (∃ j < n, x j = negInf32) →
    IsNaN32 (torchSum v n x))

/-- **The model-level contract (a)** for a variant. -/
def ModelContract (v : Variant) : Prop :=
  Schedule_Coverage v ∧ Schedule_Depth v ∧ TorchSum_Accuracy v ∧ TorchSum_AccuracyGamma v ∧
    TorchSum_AccuracyAstra v ∧ TorchSum_Special v

/-! ## (b) Binary-level statement shape (Phase 2+)

The binary is `vectorized_inner_sum<float, …>(char* data[2], int64 outer_stride, int64 out_stride,
int64 size0, int64 size1)` (`SK:462-517`), entered by a tail call from the `cascade_sum` callback with
`x0 = data`, `x1 = in_strides[1]` (outer stride; unused when `size1 = 1`), `x2 = out_stride` (only
multiplied by `j = 0`), `x3 = size0 = n`, `x4 = size1 = 1` (`wheel_recon.md` §2). It reads
`data[0]` (output pointer) and `data[1]` (input pointer) and the `4n` input bytes (read-only),
reads and writes the 4 output bytes (`*out += final_acc`, `SK:313`), and uses `0xb0 = 176` bytes of
stack in SVE128 (`stp x29, x30, [sp, #-0xb0]!`; DEFAULT `0xa0`). It is entered only for `n ≥ 4`
(`SK:653`). -/

section Binary

open Arm64
open scoped Specs.Dsl

/-- OR of the FPSR exception flags of every addition of the tree, evaluated on `x`. -/
def SumTree.flags (x : ℕ → BitVec 32) : SumTree → BitVec 32
  | .zero => 0#32
  | .leaf _ => 0#32
  | .add l r => l.flags x ||| r.flags x ||| (fpAdd fpFormat32 .RNE (l.eval x) (r.eval x)).2

/-- Stack bytes used by the SVE128 binary (`stp x29, x30, [sp, #-0xb0]!` at `0x33dc3d0`). -/
def visStackNeed : ℕ := 176

/-- Input bound for index arithmetic: `size0` is an `int64` and the binary forms byte offsets up to
`4·n` (e.g. `lsl x8, x7, #7` for `128·⌊n/32⌋`), so `n < 2^61` keeps every offset below `2^63`.
To be confirmed against the binary in Phase 2. -/
def visMaxN : ℕ := 2 ^ 61

/-- `AapcsEntry`-style subroutine triple of `Specs.Dsl.subroutine_ok` (Linux, `Program.pureMem`,
`WellFormedEntry`, `AbiPolicy.sysv`), over the **extended** trusted relation `StepReachesExt`
(definition-for-definition the same as `subroutine_ok_with`, with `StepReaches` replaced), plus an
entry invariant `entryInv` (here: `VL = 128`). -/
def subroutineOkExt {α : Type} (codeLoaded : Memory → Prop) (entry : BitVec 64)
    (spec : Specs.Dsl.Spec α) (entryInv : State → Prop) : Prop :=
  ∀ (x : α) (R : Specs.Dsl.SepProp) (s0 : State),
    Specs.Dsl.AapcsEntry s0 entry →
    Specs.Dsl.WellFormedEntry s0 →
    entryInv s0 →
    codeLoaded s0.mem →
    (s0.mem ⊨ Specs.Dsl.SepProp.sepConj (spec.pre x s0) R) →
    FPLean.Trusted.StepReachesExt Program.pureMem (Specs.Dsl.SubroutineOutcome spec x R s0) s0

/-- `code` is loaded at `entry`: each byte mapped `Perm.rx`, not lazily freed, with that value. -/
def VisCodeAt (code : List (BitVec 8)) (entry : BitVec 64) (m : Memory) : Prop :=
  ∀ i (hi : i < code.length),
    m.perm (entry + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (entry + BitVec.ofNat 64 i) = false ∧
    m.read8 (entry + BitVec.ofNat 64 i) = code[i]

/-- Input bits as a function (`0` past the end; never read there). -/
def xsFun (xs : List (BitVec 32)) : ℕ → BitVec 32 := fun i => xs.getD i 0#32

/-- Little-endian image of a binary32 array. -/
def floatBytes (xs : List (BitVec 32)) : List (BitVec 8) := xs.flatMap leBytes32

/-- Entry conditions (ghost value: the three addresses `(dataP, inP, outP)`): registers,
`4 ≤ n < 2^61`, no address wrap; memory: the pointer array and the input **read-only**, the output
word (holding `+0.0f`) read-write, the `176` bytes below `sp` (any contents). -/
def visPre (xs : List (BitVec 32)) (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 : State) :
    Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepConj
    (Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = a.1 ∧ s0.readReg64 .x3 = BitVec.ofNat 64 xs.length ∧
      s0.readReg64 .x4 = 1#64 ∧ 4 ≤ xs.length ∧ xs.length < visMaxN ∧
      a.2.1.toNat + 4 * xs.length ≤ 2 ^ 64))
    (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.1 (leBytes64 a.2.2 ++ leBytes64 a.2.1))
      (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.2.1 (floatBytes xs))
        (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytes a.2.2 (leBytes32 0#32))
          (Specs.Dsl.stackFrame s0 visStackNeed))))

/-- Exit: pointer array and input unchanged, the stack frame returned (any contents), the output
word holds some `r` with `Q s0 sf r`. -/
def visPost (xs : List (BitVec 32)) (Q : State → State → BitVec 32 → Prop)
    (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 sf : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepExists fun r : BitVec 32 =>
    Specs.Dsl.SepProp.sepConj (Specs.Dsl.SepProp.pure (Q s0 sf r))
      (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.1 (leBytes64 a.2.2 ++ leBytes64 a.2.1))
        (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.2.1 (floatBytes xs))
          (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytes a.2.2 (leBytes32 r))
            (Specs.Dsl.stackFrame s0 visStackNeed))))

/-- The spec with exit predicate `Q`. -/
def visSpec (xs : List (BitVec 32)) (Q : State → State → BitVec 32 → Prop) :
    Specs.Dsl.Spec (BitVec 64 × BitVec 64 × BitVec 64) where
  pre := visPre xs
  post := visPost xs Q

/-- T1 exit predicate (bit-exact, versioned layer): the stored value is the model's
`torchSum .neonWheel n x` (`= +0 ⊕ vecInnerSum`), and **FPSR policy**: `FPSR = FPSR₀ ||| flags`,
the OR of the exception flags of every addition of the schedule. -/
def visT1Post (xs : List (BitVec 32)) (s0 sf : State) (r : BitVec 32) : Prop :=
  r = torchSum .neonWheel xs.length (xsFun xs) ∧
    sf.fpsr = s0.fpsr ||| (schedule .neonWheel xs.length).flags (xsFun xs)

/-- Contract exit predicate (frozen layer): finite result within the budget; FPSR flags are only
set, never cleared (which flags is not part of the contract). -/
def visContractPost (xs : List (BitVec 32)) (s0 sf : State) (r : BitVec 32) : Prop :=
  IsFinite32 r ∧
    |toReal32 r - realSum xs.length (xsFun xs)| ≤
      ((1 + u32) ^ depthD xs.length - 1) * absSum xs.length (xsFun xs) ∧
    ∃ f : BitVec 32, sf.fpsr = s0.fpsr ||| f

/-- Entry invariant: SVE vector length 128 bits (`ZCR_EL1.LEN = 0`), required by the SVE128 scalar
tail (`whilelo`/`ld1w`/`FADDA` stepping by 4). -/
def VL128 (s0 : State) : Prop := s0.sve.vlLen = 0

/-- **(b) T1, intended statement** for the code bytes `code` placed at `entry`: total correctness
over the extended trusted ISA, bit-exact result and FPSR. -/
def VisT1 (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    subroutineOkExt (VisCodeAt code entry) entry (visSpec xs (visT1Post xs)) VL128

/-- **(b) The binary-level contract, intended statement**: on admissible inputs, the binary
terminates without fault, preserves the AAPCS64 callee-saved state and the caller's frame, touches
only the resources in `visPre`, and stores a finite result within the budget. Proof plan:
`VisT1 code` + `ModelContract .neonWheel` (`TorchSum_Accuracy`). -/
def VisContract (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), Admissible xs.length (xsFun xs) →
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    subroutineOkExt (VisCodeAt code entry) entry (visSpec xs (visContractPost xs)) VL128

end Binary

end FPLean.TorchSum
