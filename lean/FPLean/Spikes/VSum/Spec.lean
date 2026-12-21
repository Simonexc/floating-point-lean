-- STATUS: PROPOSED (not approved)
import Specs.Dsl
import FPLean.Trusted.ISAExt
import FPLean.Spikes.VSum.SpecModel

/-!
# T1 for the NEON `vsum` spike, over the trusted extended machine `StepExt`

Binary: `kernels/spike_vsum/vsum.o` (`clang -O2 --target=aarch64-linux-gnu`, 56 instructions;
the vector loop contains `fadd v0.4s, v0.4s, v1.4s`, which AlphaProof's `Arm64.Step` rejects).
C source and IEEE model: `SpecModel.lean`.

**No ProofLib in this file.** The judgment is `subroutineOkExt`, a literal copy of AlphaProof Code's
`Specs.Dsl.subroutine_ok` (`= subroutine_ok_with .sysv Program.pureMem codeLoaded entry spec
WellFormedEntry`, `vendor/.../Specs/Dsl/Core.lean`, `Linux.lean`) in which `Arm64.StepReaches` is
replaced by `FPLean.Trusted.StepReachesExt` (trusted extension T-3, `Trusted/ISAExt.lean`). Reading:

for every ghost value (buffer address `x`), every caller frame `R`, every machine state `s0` with
`s0.pc = entry`, `.Running`, `sp` 16-byte aligned, `WellFormedEntry s0`, the code bytes loaded at
`entry` (`CodeAt`: mapped `rx`, not lazily freed, exact bytes) and `s0.mem ⊨ pre ∗ R`:
`StepReachesExt Program.pureMem (SubroutineOutcome spec x R s0) s0`, i.e. **every** `StepExt`
execution from `s0` stays `.Running` and can step until it reaches a state `sf` that has returned
(`pc = x30₀`, `sp = sp₀`, `.Running`), preserved x19–x29 and d8–d15 (`CallingConventionPreserved`,
plus the `.sysv` policy), and satisfies `sf.mem ⊨ post ∗ R` (the caller frame `R` is intact). With
`onPanic`/`onExit`/`onOom` at their default `⌜False⌝`, no execution may fault, halt, exit or run
out of memory: total correctness.

`vsumDslSpec xs`: pre `x0 = x ∧ x1 = n ∧ x + 4n ≤ 2^64` and the `4n` bytes at `x` hold `xs`
(little-endian, owned); post `v0 = zeroExtend 128 (vsumModel xs)`, `FPSR = FPSR₀ ||| vsumFlags xs`,
buffer unchanged. Model assumption: `FPCR = 0` (AlphaProof's T-2 assumption, also T-3's).
-/

set_option autoImplicit false

namespace FPLean.Spikes.VSum

open Arm64 FPLean.Trusted FPLean.Spikes.Sum

/-- `Specs.Dsl.subroutine_ok`, over the extended machine (`StepReachesExt` for `StepReaches`). -/
def subroutineOkExt {α : Type} (codeLoaded : Memory → Prop) (entry : BitVec 64)
    (spec : Specs.Dsl.Spec α) : Prop :=
  ∀ (x : α) (R : Specs.Dsl.SepProp) (s0 : State),
    Specs.Dsl.AapcsEntry s0 entry →
    Specs.Dsl.WellFormedEntry s0 →
    codeLoaded s0.mem →
    Specs.Dsl.SepProp.Satisfies (Specs.Dsl.SepProp.sepConj (spec.pre x s0) R) s0.mem →
    StepReachesExt Program.pureMem (Specs.Dsl.SubroutineOutcome spec x R s0) s0

/-- The 56 instruction words of `vsum` (`.text` of `kernels/spike_vsum/vsum.o`; pinned to the
    proof's code atom, which splices the object file, by `vsumAtom_bytes`). -/
def vsumWords : List (BitVec 32) :=
  [0xf100103f#32, 0x54000082#32, 0x6f00e400#32, 0xaa1f03e8#32, 0x1400000b#32, 0x6f00e400#32,
    0xaa1f03e9#32, 0xaa0003ea#32, 0x3cc10541#32, 0x9100212b#32, 0x91001128#32, 0xeb01017f#32,
    0x4e21d400#32, 0xaa0803e9#32, 0x54ffff49#32, 0x7e30d801#32, 0x5e140402#32, 0xeb080029#32,
    0x5e1c0400#32, 0x1e212841#32, 0x1e212800#32, 0x54000449#32, 0xf100213f#32, 0x54000343#32,
    0x8b08080b#32, 0x927df12a#32, 0x8b0a0108#32, 0xaa0a03ec#32, 0x9100416b#32, 0xad7f8961#32,
    0xf100218c#32, 0x9100816b#32, 0x5e0c0423#32, 0x1e212800#32, 0x5e140424#32, 0x5e1c0421#32,
    0x1e232800#32, 0x5e140443#32, 0x1e242800#32, 0x1e212800#32, 0x5e0c0441#32, 0x1e222800#32,
    0x1e212800#32, 0x5e1c0441#32, 0x1e232800#32, 0x1e212800#32, 0x54fffde1#32, 0xeb0a013f#32,
    0x540000e0#32, 0x8b080809#32, 0xcb080028#32, 0xbc404521#32, 0xf1000508#32, 0x1e212800#32,
    0x54ffffa1#32, 0xd65f03c0#32]

/-- The 224 code bytes of `vsum`, little-endian. -/
def vsumCodeBytes : List (BitVec 8) := vsumWords.flatMap Arm64.leBytes32

/-- `code` is loaded at `entry`: each byte mapped `Perm.rx`, not lazily freed, with that value
    (same text as `FPLean.Skeleton.CodeAt`). -/
def CodeAt (code : List (BitVec 8)) (entry : BitVec 64) (m : Memory) : Prop :=
  ∀ i (hi : i < code.length),
    m.perm (entry + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (entry + BitVec.ofNat 64 i) = false ∧
    m.read8 (entry + BitVec.ofNat 64 i) = code[i]

/-- Pre: `x0 = x`, `x1 = n`, no address wrap, and the `4n` bytes at `x` are owned and hold `xs`. -/
def vsumPre (xs : List (BitVec 32)) (x : BitVec 64) (s0 : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepConj
    (Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = x ∧ s0.readReg64 .x1 = BitVec.ofNat 64 xs.length ∧
      x.toNat + 4 * xs.length ≤ 2 ^ 64))
    (Specs.Dsl.pointsToBytes x (floatBytes xs))

/-- Bit-exact (T1) post: `v0 = zeroExtend 128 (vsumModel xs)`, `FPSR = FPSR₀ ||| vsumFlags xs`. -/
def vsumT1Post (xs : List (BitVec 32)) (s0 sf : State) : Prop :=
  sf.readVReg128 0#5 = (vsumModel xs).zeroExtend 128 ∧ sf.fpsr = s0.fpsr ||| vsumFlags xs

/-- The `vsum` contract; the buffer is returned unchanged. -/
def vsumDslSpec (xs : List (BitVec 32)) : Specs.Dsl.Spec (BitVec 64) where
  pre := fun x s0 => vsumPre xs x s0
  post := fun x s0 sf =>
    Specs.Dsl.SepProp.sepConj (Specs.Dsl.SepProp.pure (vsumT1Post xs s0 sf))
      (Specs.Dsl.pointsToBytes x (floatBytes xs))

/-- Placement side conditions on the entry address (4-byte aligned, code below `2^48`). -/
def EntryOk (entry : BitVec 64) : Prop := entry.toNat % 4 = 0 ∧ entry.toNat + 224 ≤ 2 ^ 48

/-- **T1 for `vsum`, all `n`, over `StepExt`.** -/
def VSumT1 : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), EntryOk entry →
    subroutineOkExt (CodeAt vsumCodeBytes entry) entry (vsumDslSpec xs)

end FPLean.Spikes.VSum
