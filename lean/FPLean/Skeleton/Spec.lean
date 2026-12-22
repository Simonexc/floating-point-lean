-- STATUS: SUPERSEDED (by Skeleton/SpecTrustedV2.lean, skeleton v2)
import FPLean.Spikes.Sum.Spec
import FPLean.Skeleton.SpecReal
import FPLean.Skeleton.SpecTrustedV1

/-!
# Walking skeleton: binary → real-number error bound for the scalar `sum` (Phase 1, item 4)

Binary: `kernels/spike_sum/sum.o` (clang -O2, 7 instructions, one loop), code atom `sumAtom`
(`Spikes/Sum/Atoms.lean`). C source:
`float sum(const float *x, size_t n) { float s = 0.0f; for (size_t i = 0; i < n; i++) s += x[i]; return s; }`.

`SkeletonSum` composes T1 (`FPLean.Spikes.Sum.sum_T1`, all `n`) with T2
(`FPLean.Lemmas.foldl_fadd32_error_of_bound`, the sequential-sum corollary of the generic tree bound)
into a single AAPCS64 contract whose postcondition is a statement about real numbers.

## Reading

For every `onExit`, every link placement `pl` of the code atom, every array `xs` of binary32 bit
patterns that is **admissible** (`SumAdmissible`: all elements finite, `(1+u)^(n-1)·Σ|xᵢ| < 2^128 - 2^103`
and `(n-1)·u < 1`, with `u = 2^-24`, `n = xs.length`), every buffer address `x` and read permission
`dq`, and (inside `AbiCallOk`) every entry register file `rb` with `sp` 16-byte aligned and every
caller stack capacity: if on entry `x0 = x`, `x1 = n`, `x.toNat + 4n ≤ 2^64` and the `4n` bytes at `x`
hold the little-endian encodings of `xs` (`ptsTo x dq (floatBytes xs)`), then

* **termination**: execution reaches `pc = rb.x30` (the return address) in finitely many steps on
  every path — `AbiCallOk` is built on `Reaches`, ProofLib's *total*-correctness judgment;
* **no fault / no exit**: because the statement holds for *every* `onExit`, in particular
  `onExit = fun _ => False`, no execution may stop the process (fault, exit, panic, OOM) before
  returning; this is the instance consumed by ProofLib's adequacy bridge
  `AtomSep.DslBridge.abiCallOk_to_subroutine_ok`, which `Skeleton/Adequacy.lean` uses to restate
  the theorem in trusted vocabulary (`SkeletonSumTrusted`, `Skeleton/SpecTrusted.lean`:
  `Specs.Dsl.subroutine_ok`, i.e. `StepReaches` over `Arm64.Step Program.pureMem`);
* **ABI**: callee-saved registers `x19–x29`, `sp`, low 64 bits of `v8–v15` preserved
  (`CalleeSavedPreserved`), the caller's stack below `sp` preserved, and, by the separation-logic
  frame, all memory not owned by the precondition unchanged; the buffer is returned with the same
  bytes (`ptsTo x dq (floatBytes xs)` in the post);
* **result**: `v0 = zeroExtend 128 r` (so `s0 = r` and the upper 96 bits of `v0` are zero) for some
  binary32 `r` that is **finite** and satisfies
  `|toReal32 r - Σ toReal32 xᵢ| ≤ γ_{n-1} · Σ |toReal32 xᵢ|`, `γ_h = h·u/(1-h·u)`;
* **flags**: `FPSR = FPSR₀ ||| sumFlags xs` (bit-level, as in T1).

Model assumptions (inherited from T1): `FPCR = 0` (RNE, FZ = 0, DN = 0), AlphaProof Code's trusted
AArch64 ISA model, `Program.pureMem` (no syscalls), single thread.
-/

set_option autoImplicit false

namespace FPLean.Skeleton

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- AAPCS64 contract of `sum` with a real-number postcondition. The precondition is that of
`FPLean.Spikes.Sum.sumSpec` (identical text). -/
def sumRealSpec (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = x ∧ rb.x1 = BitVec.ofNat 64 xs.length ∧ x.toNat + 4 * xs.length ≤ 2 ^ 64⌝ ∗
      ptsTo x dq (floatBytes xs)
  post := fun rb rb' =>
    ⌜∃ r : BitVec 32, rb'.simd.v0 = r.zeroExtend 128 ∧ SumAccurate xs r ∧
        rb'.fpsr = rb.fpsr ||| sumFlags xs⌝ ∗
      ptsTo x dq (floatBytes xs)

/-- **Walking skeleton (T1 ∘ T2).** The `sum` binary, on every admissible input, terminates,
returns per AAPCS64 without fault, leaves memory unchanged, and returns a finite `s0` within
`γ_{n-1} · Σ|xᵢ|` of the exact real sum. -/
def SkeletonSum : Prop :=
  ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64)
    (dq : Dfrac), SumAdmissible xs →
    AbiCallOk onExit (pl.atomAddr sumAtom.id) (CodeAtomLoaded sumAtom pl) (sumRealSpec xs x dq)

end FPLean.Skeleton
