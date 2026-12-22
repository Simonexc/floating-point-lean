-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Arm64.Trusted.ISA.Semantics

/-!
# Trusted ISA extension: vector `FADD .4S` and SVE `FADDA .S` (`FPLean.Trusted`)

**Trusted base addition** (see `README.md` in this directory and `TRUSTED.md`). Definitions only,
no theorems. AlphaProof Code's AArch64 model (`vendor/code-verification`, not edited) rejects these
two forms:

* `FADD <Vd>.4S, <Vn>.4S, <Vm>.4S` (AdvSIMD three-same, `Q = 1`, `U = 0`, `sz = 0`,
  opcode `11010`): `Arm64.decode` returns `.simd…` and evaluation sets status `.Exception`
  ("vector FP not modeled", `AsmCore/Pure/SimdOps.lean`, `evalSimdThreeSameExt`);
* `FADDA <Sdn>, <Pg>, <Sdn>, <Zm>.S` (SVE floating-point serial reduction, `size = 10`):
  `Arm64.decode` returns `none`, so `Step` halts (`Step.halt_unmapped`).

Here each form is given its Arm ASL semantics, built only from AlphaProof's own scalar binary32
`fpAdd fpFormat32 .RNE` (the exact function AlphaProof's scalar `FADD <Sd>, <Sn>, <Sm>` uses via
`fp2Op fpFormat32 2`) and AlphaProof's own state accessors. FPSR exception flags are ORed into
`FPSR` exactly as AlphaProof's scalar `FADD` does (`orFpsr`), one OR per `FPAdd` call. The `FPCR`
assumption is AlphaProof's: `FPCR = 0` (RNE, `FZ = 0`, `DN = 0`, `AH = 0`, untrapped).

The extended transition relation `StepExt` executes our semantics on exactly the 32-bit words that
`decodeExt` claims, and is `Arm64.Step` on every other word (`StepExt.base` requires the fetched word
to be unclaimed). No `CpuProgram`/`Step` hook exists in AlphaProof's model (the only parameter of
`CpuProgram` is the `SVC` relation), hence a separate relation.
-/

set_option autoImplicit false

namespace FPLean.Trusted

open AsmCore Arm64

/-! ## Instruction forms and decoding -/

/-- The instruction forms added by this extension. Register fields are raw encoding fields. -/
inductive ExtInstr where
  /-- `FADD <Vd>.4S, <Vn>.4S, <Vm>.4S`. -/
  | faddV4S (rm rn rd : BitVec 5)
  /-- `FADDA <Sdn>, <Pg>, <Sdn>, <Zm>.S` (governing predicate `P0..P7`). -/
  | faddaS (pg : BitVec 3) (zm vdn : BitVec 5)
  deriving DecidableEq, Repr

/-- Decode the words this extension claims; `none` for every other word.

* `FADD (vector)`, single precision, `Q = 1` (Arm ARM C7.2, "FADD (vector)"):
  `0 Q=1 U=0 01110 0 sz=0 1 | Rm | 11010 1 | Rn | Rd`, i.e. bits `[31:21] = 0b01001110001`,
  bits `[15:10] = 0b110101`; equivalently `w &&& 0xFFE0FC00 = 0x4E20D400`
  (`fadd v0.4s, v1.4s, v2.4s` = `0x4E22D420`).
* `FADDA`, `size = 10` (Arm ARM C8.2, "FADDA"):
  `01100101 size=10 011000 001 | Pg | Zm | Vdn`, i.e. bits `[31:13] = 0b0110010110011000001`;
  equivalently `w &&& 0xFFFFE000 = 0x65982000` (`fadda s2, p0, s2, z3.s` = `0x65982062`). -/
def decodeExt (w : BitVec 32) : Option ExtInstr :=
  if w.extractLsb' 21 11 = 0b01001110001#11 ∧ w.extractLsb' 10 6 = 0b110101#6 then
    some (.faddV4S (w.extractLsb' 16 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5))
  else if w.extractLsb' 13 19 = 0b0110010110011000001#19 then
    some (.faddaS (w.extractLsb' 10 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5))
  else none

/-! ## Semantics -/

/-- ASL `FPAdd(op1, op2, FPCR)` on binary32 with `FPCR = 0`: AlphaProof's `fpAdd`, returning
    `(result, FPSR exception flags)`. -/
def fpAdd32F (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  fpAdd fpFormat32 .RNE a b

/-- Lane `e` (`0..3`) of a 128-bit value as binary32 (ASL `Elem[x, e, 32]`). -/
def lane32 (x : BitVec 128) (e : Nat) : BitVec 32 :=
  x.extractLsb' (32 * e) 32

/-- ASL `FADD (vector)` `.4S` (`aarch64/instrs/float/arithmetic/add-sub/vector`, `pair = FALSE`):
    ```
    operand1 = V[n, 128]; operand2 = V[m, 128];
    for e = 0 to 3
        Elem[result, e, 32] = FPAdd(Elem[operand1, e, 32], Elem[operand2, e, 32], FPCR);
    V[d, 128] = result;
    ```
    Flags of all four `FPAdd` calls are accumulated into `FPSR`. `writeVReg128` also clears
    `Z[d]` bits above 128 (ASL `V[]` write under SVE), as in AlphaProof's own vector writes. -/
def execFaddV4S {OsExt VmExt : Type} (rm rn rd : BitVec 5) (s : CpuState OsExt VmExt) :
    CpuState OsExt VmExt :=
  let op1 := s.readVReg128 rn
  let op2 := s.readVReg128 rm
  let r0 := fpAdd32F (lane32 op1 0) (lane32 op2 0)
  let r1 := fpAdd32F (lane32 op1 1) (lane32 op2 1)
  let r2 := fpAdd32F (lane32 op1 2) (lane32 op2 2)
  let r3 := fpAdd32F (lane32 op1 3) (lane32 op2 3)
  let result : BitVec 128 := r3.1 ++ r2.1 ++ r1.1 ++ r0.1
  ((s.writeVReg128 rd result).orFpsr (r0.2 ||| r1.2 ||| r2.2 ||| r3.2)).advancePC

/-- The ASL `FADDA` loop: for `e` from `e0` upwards, `rem` elements, add every active element of
    `z` (predicate bit `mask[4 * e]`, ASL `ActivePredicateElement(mask, e, 32)`) to the accumulator
    in order, with `FPAdd(acc, element)`; inactive elements are skipped. Returns the final
    accumulator and the OR of all `FPAdd` flags. -/
def faddaLoop (mask : BitVec 256) (z : BitVec 2048) : Nat → Nat → BitVec 32 → BitVec 32 →
    BitVec 32 × BitVec 32
  | 0, _, acc, flags => (acc, flags)
  | rem + 1, e, acc, flags =>
    if Sve.activePredElem mask e 4 then
      let r := fpAdd32F acc (Sve.getZElem z e 32)
      faddaLoop mask z rem (e + 1) r.1 (flags ||| r.2)
    else
      faddaLoop mask z rem (e + 1) acc flags

/-- ASL `FADDA` `.S` (`sve/sve_fp_slowreduce`, `esize = 32`):
    ```
    mask = P[g, PL]; operand1 = V[dn, 32];
    operand2 = if AnyActiveElement(mask, 32) then Z[m, VL] else Zeros(VL);
    result = operand1;
    for e = 0 to VL DIV 32 - 1
        if ActivePredicateElement(mask, e, 32) then
            result = FPAdd(result, Elem[operand2, e, 32], FPCR);
    V[dn, 32] = result;
    ```
    (`operand2 = Zeros` when no element is active never reaches `FPAdd`.) The write `V[dn, 32]`
    zero-extends to 128 bits and clears `Z[dn]` above 128 (`writeVReg32`). -/
def execFaddaS {OsExt VmExt : Type} (pg : BitVec 3) (zm vdn : BitVec 5) (s : CpuState OsExt VmExt) :
    CpuState OsExt VmExt :=
  let mask := s.readPReg (pg.zeroExtend 4)
  let z := s.readZReg zm
  let elements := SveElemSize.S32.lanes s.sve.vlBytes
  let r := faddaLoop mask z elements 0 (s.readVReg32 vdn) 0#32
  ((s.writeVReg32 vdn r.1).orFpsr r.2).advancePC

/-- Execute an extension instruction. -/
def execExt {OsExt VmExt : Type} (i : ExtInstr) (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  match i with
  | .faddV4S rm rn rd => execFaddV4S rm rn rd s
  | .faddaS pg zm vdn => execFaddaS pg zm vdn s

/-! ## Extended transition relation -/

/-- The raw instruction word at `pc`, under exactly the alignment and executability conditions of
    `CpuProgram.fetchMem` (which is `decode` applied to this word). -/
def fetchWord {VmExt : Type} (m : Mem VmExt) (pc : BitVec 64) : Option (BitVec 32) :=
  if pc.toNat % 4 ≠ 0 then none
  else if !m.canExec pc 4 then none
  else some (m.read32 pc)

/-- `s` does not fetch a word claimed by the extension. -/
def NoExtAt {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : Prop :=
  ∀ w, fetchWord s.mem s.pc = some w → decodeExt w = none

/-- Extended small-step relation: AlphaProof's `Step` on every state whose fetched word is not
    claimed by `decodeExt`, and `execExt` on the claimed words. -/
inductive StepExt {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  | base {s s' : CpuState OsExt VmExt} (h_noext : NoExtAt s) (h_step : Step prog s s') :
      StepExt prog s s'
  | ext {s : CpuState OsExt VmExt} {w : BitVec 32} {i : ExtInstr}
      (h_run : s.status = .Running)
      (h_fetch : fetchWord s.mem s.pc = some w)
      (h_dec : decodeExt w = some i) :
      StepExt prog s (execExt i s)

/-- Reflexive-transitive closure of `StepExt` (as `Arm64.Steps`). -/
inductive StepsExt {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  | refl (s : CpuState OsExt VmExt) : StepsExt prog s s
  | step {s1 s2 s3 : CpuState OsExt VmExt} (h1 : StepExt prog s1 s2) (h2 : StepsExt prog s2 s3) :
      StepsExt prog s1 s3

/-- Demonic reachability over `StepExt` (as `Arm64.StepReaches`). -/
inductive StepReachesExt {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt)
    (done : CpuState OsExt VmExt → Prop) : CpuState OsExt VmExt → Prop where
  | here {s : CpuState OsExt VmExt} (hdone : done s) : StepReachesExt prog done s
  | step {s : CpuState OsExt VmExt}
      (hrun : s.status = .Running)
      (hprog : ∃ s', StepExt prog s s')
      (hnext : ∀ s', StepExt prog s s' → StepReachesExt prog done s') :
      StepReachesExt prog done s

end FPLean.Trusted
