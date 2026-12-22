-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Specs.Dsl
import FPLean.Trusted.ISAExt

/-!
# Trusted judgment `subroutineOkExt` (TRUSTED.md T-8)

**Trusted base addition.** The single definition used by every T1 statement over the extended machine
(`Spikes/VSum/Spec.lean`, `Kernels/TorchSum/Spec.lean`, and later ones). Definitions only.

It is AlphaProof Code's `Specs.Dsl.subroutine_ok`
(`= subroutine_ok_with .sysv Program.pureMem codeLoaded entry spec WellFormedEntry`,
`vendor/code-verification/arm64-semantics/Specs/Dsl/Core.lean` and `Linux.lean`), copied clause for
clause, with two changes:

1. `Arm64.StepReaches` is replaced by `FPLean.Trusted.StepReachesExt` (trusted extension T-3,
   `ISAExt.lean`), which executes our `FADD .4S`/`FADDA .S` semantics on the words `decodeExt`
   claims and is `Arm64.Step` on every other word;
2. an extra entry hypothesis `entryInv s0` (for example `VL = 128` for SVE code). With
   `entryInv := fun _ => True` the judgment is exactly the copied one.

What it means (read with the vendor definitions): for every ghost value `x`, every caller frame `R`
and every state `s0` with `AapcsEntry s0 entry` (`pc = entry`, `.Running`, `sp` 16-byte aligned),
`WellFormedEntry s0`, `entryInv s0`, the code loaded (`codeLoaded s0.mem`) and `s0.mem ⊨ pre ∗ R`:
every `StepExt` execution path from `s0` stays `.Running` and can step until it reaches **some**
state that satisfies `SubroutineOutcome` (returned: `pc = x30₀`, `sp = sp₀`, `.Running`; callee-saved
registers preserved under `.sysv`; `post ∗ R` holds of that state's memory). `onPanic`/`onExit`/`onOom` are
`False`, so no execution may fault, halt, exit or run out of memory.

What it does **not** mean (see TRUSTED.md T-4/T-8):
* `Program.pureMem` is the vendor's full modelled Linux syscall table, not "no syscalls";
  an `SVC` would run that model.
* It is **not** a statement about the *first* return. `StepReachesExt.step` has no `¬ Returned`
  guard: a path may pass a state that looks returned (`pc = x30₀`, `sp = sp₀`, `.Running`) but fails
  the post, and continue to a later state that satisfies the whole outcome. `StepReachesExt.here`
  allows **zero steps**: if `x30₀ = entry` and the outcome already holds at `s0`, nothing is executed.
  Whether first-return semantics are required is an owner decision (TRUSTED.md T-4).
* It does not constrain intermediate memory accesses, beyond the fact that executions never fault,
  and separation-logic framing (`R` intact) is checked only at the reached state.
* `Returned` tests `pc`, `sp` and status; it does not require that a `ret` was executed.
-/

set_option autoImplicit false

namespace FPLean.Trusted

open Arm64

/-- `Specs.Dsl.subroutine_ok` over the extended relation `StepReachesExt`, with an entry
    invariant `entryInv`. -/
def subroutineOkExt {α : Type} (codeLoaded : Memory → Prop) (entry : BitVec 64)
    (spec : Specs.Dsl.Spec α) (entryInv : State → Prop) : Prop :=
  ∀ (x : α) (R : Specs.Dsl.SepProp) (s0 : State),
    Specs.Dsl.AapcsEntry s0 entry →
    Specs.Dsl.WellFormedEntry s0 →
    entryInv s0 →
    codeLoaded s0.mem →
    Specs.Dsl.SepProp.Satisfies (Specs.Dsl.SepProp.sepConj (spec.pre x s0) R) s0.mem →
    StepReachesExt Program.pureMem (Specs.Dsl.SubroutineOutcome spec x R s0) s0

end FPLean.Trusted
