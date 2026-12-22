-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Spec

/-!
# Spike B (Phase 2 de-risking): one cascade promotion step against `Schedule.promote`

Statement-shaped evidence for `tasks/PHASE2_SPIKES.md` item 2. Not an approved statement.

## The code

The promotion of the 4-level cascade (`SK:404-417`, `Schedule.promote`) in the pinned wheel's
SVE128 `vectorized_inner_sum<float>` (`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`; pinned word
for word in `Atoms.lean`), entered at `0x33dc580` right after the main loop of a block and the
reload of the four spilled registers, left at `0x33dc630` (the block counter update):

```
0x580..0x59c  8 × fadd  L1[k] += L0[k]                 (acc[1] += acc[0])
0x5a0         tst  x20, x6 ; b.ne 0x630                (i & (mask << lp) ≠ 0: stop)
0x5a8..0x5c4  8 × fadd  L2[k] += L1[k]                 (acc[2] += acc[1])
0x5c8         tst  x11, x6 ; b.ne 0x834                (i & (mask << 2 lp) ≠ 0: zero L1, stop)
0x5d0..0x5f0  8 × fadd  L3[k] += L2[k], movi v8 = 0    (acc[3] += acc[2])
0x5f4..0x62c  15 × mov  zero L2 (with v8) and L1
0x834..0x854  movi v12 = 0; 7 × mov (zero L1); b 0x630
```

Accumulator `k` of level `j` lives in `V(Lj k)`; all 32 SIMD registers are live:
`L0 = 1,2,3,4,5,6,7,0`, `L1 = 13..19,12`, `L2 = 25,20,21,11,24,23,22,8`,
`L3 = 27,10,26,29,9,31,30,28`. Level 0 is not zeroed here (the next block's entry `0x33dc500`
zeroes it, and the leftover path at `0x33dc658` too), so the statement leaves `L0` unchanged where
the model sets `l0 := 0`.

## The statement (`PromoteStep`)

From `0x33dc580` with the four levels holding the model's `Levels` `a` evaluated, `x6 = i` (rows
consumed), `x20 = mask << lp`, `x11 = mask << 2 lp` (`mask = 2^lp - 1`), every run reaches
`0x33dc630` with levels 1–3 holding `Schedule.promote 32 lp i a` evaluated, level 0 unchanged, all
general registers unchanged, `NZCV` from the last `tst`, and `FPSR` ORed with the flags of exactly
the additions performed (`promFlags`).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Cascade

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail FPLean.Spikes.Body

/-- The 44 words at `0x33dc580..0x33dc62c`. -/
def promWords : List (BitVec 32) :=
  [0x4e21d5ad#32, 0x4e22d5ce#32, 0x4e23d5ef#32, 0x4e24d610#32, 0x4e25d631#32, 0x4e26d652#32,
   0x4e27d673#32, 0x4e20d58c#32, 0xea06029f#32, 0x54000461#32,
   0x4e2dd739#32, 0x4e2ed694#32, 0x4e2fd6b5#32, 0x4e30d56b#32, 0x4e31d718#32, 0x4e32d6f7#32,
   0x4e33d6d6#32, 0x4e2cd508#32, 0xea06017f#32, 0x54001341#32,
   0x4e28d79c#32, 0x4f000408#32, 0x4e39d77b#32, 0x4e34d54a#32, 0x4e35d75a#32, 0x4e2bd7bd#32,
   0x4e38d529#32, 0x4e37d7ff#32, 0x4e36d7de#32,
   0x4ea81d17#32, 0x4ea81d16#32, 0x4ea81d18#32, 0x4ea81d0b#32, 0x4ea81d15#32, 0x4ea81d14#32,
   0x4ea81d19#32, 0x4ea81d0c#32, 0x4ea81d13#32, 0x4ea81d12#32, 0x4ea81d11#32, 0x4ea81d10#32,
   0x4ea81d0f#32, 0x4ea81d0e#32, 0x4ea81d0d#32]

/-- The 9 words at `0x33dc834..0x33dc854` (`base + 4 * 173`). -/
def zl1Words : List (BitVec 32) :=
  [0x4f00040c#32, 0x4eac1d93#32, 0x4eac1d92#32, 0x4eac1d91#32, 0x4eac1d90#32, 0x4eac1d8f#32,
   0x4eac1d8e#32, 0x4eac1d8d#32, 0x17ffff77#32]

theorem promWords_length : promWords.length = 44 := rfl
theorem zl1Words_length : zl1Words.length = 9 := rfl

/-- Both code regions are fetched at their offsets from `base` (`0x33dc580`). -/
def PromCode {VmExt : Type} (m : Mem VmExt) (base : BitVec 64) : Prop :=
  (∀ k (hk : k < 44), fetchWord m (pcAt base k) = some (promWords[k]'(promWords_length ▸ hk))) ∧
  (∀ k (hk : k < 9), fetchWord m (pcAt base (173 + k)) = some (zl1Words[k]'(zl1Words_length ▸ hk)))

/-- Register of accumulator `k` of levels 1, 2, 3 (level 0 is `Body.accReg`). -/
def l1Reg (k : Nat) : BitVec 5 := [13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 12#5].getD k 0#5
def l2Reg (k : Nat) : BitVec 5 := [25#5, 20#5, 21#5, 11#5, 24#5, 23#5, 22#5, 8#5].getD k 0#5
def l3Reg (k : Nat) : BitVec 5 := [27#5, 10#5, 26#5, 29#5, 9#5, 31#5, 30#5, 28#5].getD k 0#5

/-- Flags of the lane-wise fold `d[c] + s[c]`, `c < 32`, ORed in column order. -/
def foldFlags (x : Nat → BitVec 32) (d s : List SumTree) : BitVec 32 :=
  (List.range 32).foldl
    (fun f c => f ||| (fpAdd32F ((d.getD c .zero).eval x) ((s.getD c .zero).eval x)).2) 0#32

/-- Flags of the additions `promote 32 lp i a` performs (same branching as `Schedule.promote`). -/
def promFlags (x : Nat → BitVec 32) (lp i : Nat) (a : Levels) : BitVec 32 :=
  let mask := 2 ^ lp - 1
  let f1 := foldFlags x a.l1 a.l0
  let l1 := addVec a.l1 a.l0
  if i &&& (mask <<< lp) ≠ 0 then f1 else
  let f2 := foldFlags x a.l2 l1
  let l2 := addVec a.l2 l1
  if i &&& (mask <<< (2 * lp)) ≠ 0 then f1 ||| f2 else f1 ||| f2 ||| foldFlags x a.l3 l2

/-- Entry at `0x33dc580`. -/
structure PromPre {OsExt VmExt : Type} [VmMeta VmExt] (s : CpuState OsExt VmExt) (base : BitVec 64)
    (x : Nat → BitVec 32) (lp i : Nat) (a : Levels) : Prop where
  run : s.status = .Running
  pc : s.pc = base
  code : PromCode s.mem base
  l0 : ∀ k, k < 8 → s.vregs.read (accReg k) = accV x a.l0 k
  l1 : ∀ k, k < 8 → s.vregs.read (l1Reg k) = accV x a.l1 k
  l2 : ∀ k, k < 8 → s.vregs.read (l2Reg k) = accV x a.l2 k
  l3 : ∀ k, k < 8 → s.vregs.read (l3Reg k) = accV x a.l3 k
  x6 : s.regs.read 6#5 = BitVec.ofNat 64 i
  x20 : s.regs.read 20#5 = BitVec.ofNat 64 ((2 ^ lp - 1) <<< lp)
  x11 : s.regs.read 11#5 = BitVec.ofNat 64 ((2 ^ lp - 1) <<< (2 * lp))

/-- Exit at `0x33dc630` (see the module doc). -/
structure PromPost {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (base : BitVec 64)
    (x : Nat → BitVec 32) (lp i : Nat) (a : Levels) (u : CpuState OsExt VmExt) : Prop where
  run : u.status = .Running
  pc : u.pc = pcAt base 44
  mem : u.mem = s.mem
  os : u.os = s.os
  tp : u.tpidrEl0 = s.tpidrEl0
  ex : u.exclFails = s.exclFails
  dit : u.dit = s.dit
  sp : u.sp = s.sp
  vl : u.sve.vlLen = s.sve.vlLen
  regs : ∀ i, u.regs.read i = s.regs.read i
  l0 : ∀ k, k < 8 → u.vregs.read (accReg k) = accV x a.l0 k
  l1 : ∀ k, k < 8 → u.vregs.read (l1Reg k) = accV x (promote 32 lp i a).l1 k
  l2 : ∀ k, k < 8 → u.vregs.read (l2Reg k) = accV x (promote 32 lp i a).l2 k
  l3 : ∀ k, k < 8 → u.vregs.read (l3Reg k) = accV x (promote 32 lp i a).l3 k
  fpsr : u.fpsr = s.fpsr ||| promFlags x lp i a
  pst : u.pstate =
    if i &&& ((2 ^ lp - 1) <<< lp) ≠ 0 then AtomSep.logicalPState (s.regs.read 20#5 &&& s.regs.read 6#5)
    else AtomSep.logicalPState (s.regs.read 11#5 &&& s.regs.read 6#5)

/-- **Spike B statement (code level)**: one cascade promotion step, as a single `StepReachesExt`
    block over the trusted extended semantics. -/
def PromoteStep : Prop :=
  ∀ (OsExt VmExt : Type) [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (s : CpuState OsExt VmExt)
    (base : BitVec 64) (x : Nat → BitVec 32) (lp i : Nat) (a : Levels),
    a.l0.length = 32 → a.l1.length = 32 → a.l2.length = 32 → a.l3.length = 32 →
    i < 2 ^ 64 → (2 ^ lp - 1) <<< (2 * lp) < 2 ^ 64 →
    PromPre s base x lp i a → StepReachesExt prog (PromPost s base x lp i a) s

end FPLean.Spikes.Cascade
