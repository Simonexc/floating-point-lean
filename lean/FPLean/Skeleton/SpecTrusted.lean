-- STATUS: PARTLY APPROVED (CP1; approved declarations in ci/approved_statements.txt)
import Specs.Dsl
import FPLean.Skeleton.SpecReal
import FPLean.Spikes.Sum.SpecModel

/-!
# Walking skeleton in trusted vocabulary (no ProofLib in the statement)

`SkeletonSum` (`Skeleton/Spec.lean`) is stated with ProofLib's `AbiCallOk`, whose meaning is an
Iris-style weakest-precondition entailment defined inside ProofLib. This file restates the same
result with AlphaProof Code's library-specification judgment `Specs.Dsl.subroutine_ok`
(`vendor/.../Specs/Dsl/Linux.lean`, `Specs/Dsl/Core.lean`), which unfolds to the trusted operational
semantics:

`subroutine_ok codeLoaded entry spec` :=
  for every ghost value `x`, every frame `R : Specs.Dsl.SepProp` and every machine state `s0` with
  `s0.pc = entry`, `s0.status = .Running`, `sp` 16-byte aligned (`AapcsEntry`), `WellFormedEntry s0`
  (mapped addresses below `2^48`, signal-mask invariant, rlimits), `codeLoaded s0.mem`, and
  `s0.mem ⊨ spec.pre x s0 ∗ R`:
  `StepReaches Program.pureMem (SubroutineOutcome spec x R s0) s0`.

`StepReaches` (`Arm64/Trusted/ISA/Semantics.lean`) is inductive: on every branch of the
(`Arm64.Step`) execution, the machine stays `.Running` and can step until it reaches a state `sf`
satisfying the outcome; so every execution terminates in such a state (total correctness, no fault:
a faulting/halting state is not `.Running` and has no `Step`). With `onPanic`/`onExit`/`onOom` left
at their default `⌜False⌝`, the outcome is `Returned s0 sf` (`pc = x30₀`, `sp = sp₀`, `.Running`),
`CallingConventionPreserved` (x19–x29, fp, d8–d15) and `sf.mem ⊨ spec.post x s0 sf ∗ R` (the
caller's frame `R` still holds: memory outside the buffer is unchanged as far as `R` describes it).

Here the code is required to be loaded at `entry` as the 28 bytes `sumCodeBytes` (the `.text` of
`kernels/spike_sum/sum.o`, pinned to the proof's code atom by `sumCodeBytes_eq` in
`Skeleton/Adequacy.lean`), mapped execute-only (`Perm.rx`).
-/

set_option autoImplicit false

namespace FPLean.Skeleton

open Arm64 FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- The 28 code bytes of `sum` (`movi d0,#0; cbz x1,+0x14; ldr s1,[x0],#4; subs x1,x1,#1;
fadd s0,s0,s1; b.ne -0xc; ret`), little-endian. -/
def sumCodeBytes : List (BitVec 8) :=
  [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
    0x1e212800#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32

/-- `code` is loaded at `entry`: each byte mapped `Perm.rx`, not lazily freed, with that value. -/
def CodeAt (code : List (BitVec 8)) (entry : BitVec 64) (m : Memory) : Prop :=
  ∀ i (hi : i < code.length),
    m.perm (entry + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (entry + BitVec.ofNat 64 i) = false ∧
    m.read8 (entry + BitVec.ofNat 64 i) = code[i]

/-- `sum`'s precondition, ghost value `x` = buffer address: `x0 = x`, `x1 = n`, no address wrap,
and the `4n` bytes at `x` are owned read-write and hold `floatBytes xs`. -/
def sumPre (xs : List (BitVec 32)) (x : BitVec 64) (s0 : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepConj
    (Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = x ∧ s0.readReg64 .x1 = BitVec.ofNat 64 xs.length ∧
      x.toNat + 4 * xs.length ≤ 2 ^ 64))
    (Specs.Dsl.pointsToBytes x (floatBytes xs))

/-- A `sum` contract with pure register postcondition `Q s0 sf`; the buffer is returned unchanged. -/
def sumDslSpec (xs : List (BitVec 32)) (Q : State → State → Prop) : Specs.Dsl.Spec (BitVec 64) where
  pre := fun x s0 => sumPre xs x s0
  post := fun x s0 sf =>
    Specs.Dsl.SepProp.sepConj (Specs.Dsl.SepProp.pure (Q s0 sf))
      (Specs.Dsl.pointsToBytes x (floatBytes xs))

/-- Bit-exact (T1) post: `v0 = zeroExtend 128 (sumModel xs)`, `FPSR = FPSR₀ ||| sumFlags xs`. -/
def sumT1Post (xs : List (BitVec 32)) (s0 sf : State) : Prop :=
  sf.readVReg128 0#5 = (sumModel xs).zeroExtend 128 ∧ sf.fpsr = s0.fpsr ||| sumFlags xs

/-- Real-number (T1 ∘ T2) post: `v0 = zeroExtend 128 r` with `r` finite and within
`γ_{n-1} · Σ|xᵢ|` of `Σ xᵢ`; `FPSR = FPSR₀ ||| sumFlags xs`. -/
def sumRealPost (xs : List (BitVec 32)) (s0 sf : State) : Prop :=
  ∃ r : BitVec 32, sf.readVReg128 0#5 = r.zeroExtend 128 ∧ SumAccurate xs r ∧
    sf.fpsr = s0.fpsr ||| sumFlags xs

/-- Placement side conditions on the entry address (4-byte aligned, code below `2^48`). -/
def EntryOk (entry : BitVec 64) : Prop := entry.toNat % 4 = 0 ∧ entry.toNat + 28 ≤ 2 ^ 48

/-- **T1, trusted vocabulary.** -/
def SumT1Trusted : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs (sumT1Post xs))

/-- **Walking skeleton, trusted vocabulary**: binary → real-number error bound, total correctness
under `Arm64.Step Program.pureMem`. -/
def SkeletonSumTrusted : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), SumAdmissible xs → EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry (sumDslSpec xs (sumRealPost xs))

end FPLean.Skeleton
