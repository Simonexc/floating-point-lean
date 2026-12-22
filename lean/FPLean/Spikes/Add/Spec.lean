-- STATUS: SUPERSEDED (by the trusted-form judgment Trusted/Judgment.lean; ProofLib-form spike, evidence only)
import ProofLib
import FPLean.Spikes.Add.Atoms

/-!
# T1 statement for the scalar `add` spike (`kernels/spike_add/add.o`)

`float add(float a, float b) { return a + b; }`, clang -O2, AArch64.

Reading of `AddT1` (ProofLib's AAPCS64 contract judgment `AbiCallOk`, V1/AtomSep layer):
for every link placement `pl` of the code atom and every `onExit` predicate (so the function can
neither exit the process nor fault: a fault is not a clean `onExit` outcome and `onExit` may be
`False`), every 16-byte-aligned entry register file `rb` with `s0 = a`, `s1 = b` (low 32 bits of
`V0`, `V1`) and any caller stack capacity, execution from the entry of `add` terminates and
reaches `pc = rb.x30` (the return address) in a state `rb'` with
- `CalleeSavedPreserved rb rb'`: `x19..x29`, `sp`, low 64 bits of `v8..v15` unchanged;
- the caller's stack region `StackBelow rb.sp cap` and every resource not owned by the
  precondition (all other memory) unchanged (separation-logic frame);
- `V0 = zeroExtend 128 (fpAdd fpFormat32 .RNE a b).1` (S0 written, upper bits of V0 cleared);
- `FPSR = rb.fpsr ||| (fpAdd fpFormat32 .RNE a b).2` (cumulative exception flags ORed in).

Model assumptions (from AlphaProof's trusted ISA): `FPCR = 0` (RNE, FZ = 0, DN = 0, AH = 0,
untrapped exceptions); `FPCR` is not part of the modelled state.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Add

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- AAPCS64 contract of `add` for fixed operands `a`, `b`. -/
def addSpec (a b : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.simd.v0.truncate 32 = a ∧ rb.simd.v1.truncate 32 = b⌝
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = (fpAdd fpFormat32 .RNE a b).1.zeroExtend 128 ∧
      rb'.fpsr = rb.fpsr ||| (fpAdd fpFormat32 .RNE a b).2⌝

/-- T1 for `add`. -/
def AddT1 : Prop :=
  ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (a b : BitVec 32),
    AbiCallOk onExit (pl.atomAddr addAtom.id) (CodeAtomLoaded addAtom pl) (addSpec a b)

end FPLean.Spikes.Add
