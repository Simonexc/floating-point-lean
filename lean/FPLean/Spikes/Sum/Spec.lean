-- STATUS: SUPERSEDED (by the trusted-form judgment Trusted/Judgment.lean; ProofLib-form spike, evidence only)
import ProofLib
import FPLean.Spikes.Sum.Atoms
import FPLean.Spikes.Sum.SpecModel

/-!
# T1 statement for the scalar `sum` spike (`kernels/spike_sum/sum.o`)

`float sum(const float *x, size_t n) { float s = 0.0f; for (size_t i = 0; i < n; i++) s += x[i]; return s; }`
compiled with `clang -O2 -fno-vectorize -fno-slp-vectorize --target=aarch64-linux-gnu`.

IEEE model (`SpecModel.lean`): `sumModel xs` is the left fold of `fpAdd fpFormat32 .RNE` from `+0`, i.e.
`((0 + x₀) + x₁) + … + xₙ₋₁` in binary32 round-to-nearest-even (the C source order).
`sumFlags xs` is the OR of the FPSR flags raised by those additions.

Reading of `SumT1` (ProofLib's AAPCS64 contract `AbiCallOk`): for every placement, every
`onExit` (so: no process exit, no fault), every list `xs` of binary32 bit patterns, buffer address
`x` and read permission `dq` (any fraction, so read-only access suffices), from every entry state
with `x0 = x`, `x1 = n = xs.length`, `ptsTo x dq (floatBytes xs)` (the `4n` bytes at `x` hold the
little-endian encodings of `xs`, are readable, and are disjoint from the caller stack and code),
`x.toNat + 4n ≤ 2^64` (no address wrap), execution terminates and returns to `x30` with
- callee-saved registers and `sp` preserved, caller stack preserved, all unowned memory unchanged;
- the buffer unchanged (`ptsTo x dq (floatBytes xs)` returned);
- `V0 = zeroExtend 128 (sumModel xs)` (so `s0 = sumModel xs`);
- `FPSR = rb.fpsr ||| sumFlags xs`.

Model assumption: `FPCR = 0` (RNE, FZ = 0, DN = 0), as in AlphaProof's trusted ISA.
No alignment assumption on `x` is needed by the model.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Sum

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- AAPCS64 contract of `sum` for a fixed array `xs` at address `x` with read permission `dq`. -/
def sumSpec (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = x ∧ rb.x1 = BitVec.ofNat 64 xs.length ∧ x.toNat + 4 * xs.length ≤ 2 ^ 64⌝ ∗
      ptsTo x dq (floatBytes xs)
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = (sumModel xs).zeroExtend 128 ∧ rb'.fpsr = rb.fpsr ||| sumFlags xs⌝ ∗
      ptsTo x dq (floatBytes xs)

/-- T1 for `sum`, for all `n`. -/
def SumT1 : Prop :=
  ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64)
    (dq : Dfrac),
    AbiCallOk onExit (pl.atomAddr sumAtom.id) (CodeAtomLoaded sumAtom pl) (sumSpec xs x dq)

end FPLean.Spikes.Sum
