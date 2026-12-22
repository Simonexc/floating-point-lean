-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.SveTail.Reentry
import FPLean.Kernels.TorchSum.Schedule

/-!
# Spike A (Phase 2 de-risking): one iteration of the unrolled 8-accumulator main loop body

Statement-shaped evidence for `tasks/PHASE2_SPIKES.md` item 1. Not an approved statement.

The code is the main loop of the pinned wheel's SVE128 `vectorized_inner_sum<float>`
(`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`, `0x33dc530..0x33dc570`, pinned word for word in
`Atoms.lean`): one iteration loads one row of `32` floats (`128` bytes, eight `q` chunks) and adds
chunk `k` lane-wise into accumulator `k` (the eight vector `FADD .4S`), then `cmp x0, x5; b.ne`:

```
+0x00 ldp  q10, q11, [x0]          chunks 0, 1     +0x24 fadd v5 += v22   acc 4
+0x04 ldp  q22, q21, [x0, #0x40]   chunks 4, 5     +0x28 fadd v6 += v21   acc 5
+0x08 add  x0, x0, #0x80                           +0x2c fadd v4 += v10   acc 3
+0x0c fadd v1 += v10   acc 0                       +0x30 ldur q10, [x0, #-0x10]  chunk 7
+0x10 ldur q10, [x0, #-0x60]  chunk 2              +0x34 fadd v7 += v11   acc 6
+0x14 fadd v2 += v11   acc 1                       +0x38 fadd v0 += v10   acc 7
+0x18 ldur q11, [x0, #-0x20]  chunk 6              +0x3c cmp  x0, x5
+0x1c fadd v3 += v10   acc 2                       +0x40 b.ne +0x00
+0x20 ldur q10, [x0, #-0x50]  chunk 3              +0x44 (exit)
```

Accumulator `k` (columns `4k .. 4k+3` of `Schedule.multiRowSum`'s width-32 row) lives in
`V((k + 1) mod 8)`.

**The statement** (`BodyIter`) is one `StepReachesExt` fact over the trusted extended semantics:
from the loop head with level-0 accumulators `acc` (32 `SumTree`s, the model's `l0`) and the row
pointer at row `r`, every run reaches the loop head again (`x0 + 128 ≠ x5`) or the exit
(`x0 + 128 = x5`) with
* the accumulator lanes equal to the evaluated model accumulators after one more row,
  `Schedule.addRows 32 acc r 1`;
* `x0` advanced by 128 bytes, `NZCV` from `cmp x0, x5`, all other general registers unchanged;
* `FPSR` = the entry `FPSR` ORed with the flags of the 32 lane additions (`rowFlags`);
* memory, OS state, `TPIDR_EL0`, the exclusive-failure oracle, `DIT`, `SP` and `VL` unchanged;
  SIMD registers other than the accumulators and the scratch registers `V10, V11, V21, V22`
  unchanged.

It is a full-state block (as `Spikes/SveTail/Block.lean`): ProofLib's symbolic stepper cannot
execute the vector `FADD` (AlphaProof's evaluator returns an exception for it), so the body is
executed instruction by instruction over `StepExt`. `Glue.lean` composes it with ProofLib
segments on both sides.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Body

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail

/-- The 17 instruction words at `0x33dc530..0x33dc570`. -/
def bodyWords : List (BitVec 32) :=
  [0xad402c0a#32, 0xad425416#32, 0x91020000#32, 0x4e2ad421#32, 0x3cda000a#32, 0x4e2bd442#32,
   0x3cde000b#32, 0x4e2ad463#32, 0x3cdb000a#32, 0x4e36d4a5#32, 0x4e35d4c6#32, 0x4e2ad484#32,
   0x3cdf000a#32, 0x4e2bd4e7#32, 0x4e2ad400#32, 0xeb05001f#32, 0x54fffe01#32]

theorem bodyWords_length : bodyWords.length = 17 := rfl

/-- The body's words are fetched at `base`. -/
def BodyCode {VmExt : Type} (m : Mem VmExt) (base : BitVec 64) : Prop :=
  ∀ k (hk : k < 17), fetchWord m (pcAt base k) = some (bodyWords[k]'(bodyWords_length ▸ hk))

/-- The register holding accumulator `k` (`k < 8`). -/
def accReg (k : Nat) : BitVec 5 := BitVec.ofNat 5 ((k + 1) % 8)

/-- Four binary32 lanes packed as a 128-bit vector (lane `0` lowest). -/
def lanes4 (f : Nat → BitVec 32) : BitVec 128 := f 3 ++ f 2 ++ f 1 ++ f 0

/-- Accumulator `k` of the model's level-0 row `acc`, evaluated on the input `x`. -/
def accV (x : Nat → BitVec 32) (acc : List SumTree) (k : Nat) : BitVec 128 :=
  lanes4 fun l => (acc.getD (4 * k + l) .zero).eval x

/-- Four lanes grouped as two 64-bit halves, the shape of a little-endian 16-byte load
    (`Mem.read128` is `read64 (a + 8) ++ read64 a`). Same bits as `lanes4`. -/
def lanes22 (f : Nat → BitVec 32) : BitVec 128 := (f 3 ++ f 2) ++ (f 1 ++ f 0)

/-- Chunk `k` of input row `r` (elements `32 r + 4 k .. 32 r + 4 k + 3`). -/
def rowV (x : Nat → BitVec 32) (r k : Nat) : BitVec 128 :=
  lanes22 fun l => x (32 * r + 4 * k + l)

/-- FPSR flags of the 32 lane additions `acc[c] + x (32 r + c)`, ORed in column order. -/
def rowFlags (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat) : BitVec 32 :=
  (List.range 32).foldl
    (fun f c => f ||| (fpAdd32F ((acc.getD c .zero).eval x) (x (32 * r + c))).2) 0#32

/-- SIMD registers the body writes: the eight accumulators and the scratch `V10, V11, V21, V22`. -/
def bodyWrites (i : BitVec 5) : Bool :=
  i.toNat < 8 || i = 10#5 || i = 11#5 || i = 21#5 || i = 22#5

/-- Entry: at the loop head `base`, `x0 = p` (row `r`), the accumulators hold `acc` evaluated, and
    the eight chunks of row `r` are readable at `p` with the input values. -/
structure BodyPre {OsExt VmExt : Type} [VmMeta VmExt] (s : CpuState OsExt VmExt) (base p : BitVec 64)
    (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat) : Prop where
  run : s.status = .Running
  pc : s.pc = base
  code : BodyCode s.mem base
  x0 : s.regs.read 0#5 = p
  accs : ∀ k, k < 8 → s.vregs.read (accReg k) = accV x acc k
  data : ∀ k, k < 8 → s.mem.canRead (p + BitVec.ofNat 64 (16 * k)) 16 = true ∧
    s.mem.read128 (p + BitVec.ofNat 64 (16 * k)) = rowV x r k

/-- Exit of one iteration (see the module doc). -/
structure BodyPost {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (base p : BitVec 64)
    (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat) (u : CpuState OsExt VmExt) : Prop where
  run : u.status = .Running
  pc : u.pc = if p + 0x80#64 = s.regs.read 5#5 then pcAt base 17 else base
  mem : u.mem = s.mem
  os : u.os = s.os
  tp : u.tpidrEl0 = s.tpidrEl0
  ex : u.exclFails = s.exclFails
  dit : u.dit = s.dit
  sp : u.sp = s.sp
  vl : u.sve.vlLen = s.sve.vlLen
  x0 : u.regs.read 0#5 = p + 0x80#64
  regs : ∀ i, i ≠ 0#5 → u.regs.read i = s.regs.read i
  accs : ∀ k, k < 8 → u.vregs.read (accReg k) = accV x (addRows 32 acc r 1) k
  vregs : ∀ i, bodyWrites i = false → u.vregs.read i = s.vregs.read i
  fpsr : u.fpsr = s.fpsr ||| rowFlags x acc r
  pst : u.pstate = AtomSep.subPState (p + 0x80#64) (s.regs.read 5#5)

/-- **Spike A statement**: one iteration of the unrolled 8-accumulator body, as a single
    `StepReachesExt` block over the trusted extended semantics. -/
def BodyIter : Prop :=
  ∀ (OsExt VmExt : Type) [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (s : CpuState OsExt VmExt)
    (base p : BitVec 64) (x : Nat → BitVec 32) (acc : List SumTree) (r : Nat),
    acc.length = 32 → BodyPre s base p x acc r → StepReachesExt prog (BodyPost s base p x acc r) s

end FPLean.Spikes.Body
