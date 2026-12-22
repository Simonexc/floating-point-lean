-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Trusted.ISAExt

/-!
# SVE-state spike: the flagship's predicated SVE128 tail as a full-state `StepReachesExt` block

Evidence for owner decision 3 (T1 route), `tasks/CP1_FIXES.md` item 6, Astra review S5. Report:
`reports/phase1/sve_spike.md`. **No ProofLib in this file**: only AlphaProof's trusted state and
`Arm64` vocabulary and the trusted extension `FPLean.Trusted` (T-3).

## Code

`tailWords` are the 7 words at `0x33dc7a0 … 0x33dc7b8` of the torch 2.16.0 aarch64 wheel's
`libtorch_cpu.so`, SVE128 `vectorized_inner_sum<float>` (`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`
lines 254–260; pinned in `Atoms.lean`):

```
+0x00  25a51fe0  whilelo p0.s, xzr, x5
+0x04  d503201f  nop
+0x08  a54040c3  L: ld1w {z3.s}, p0/z, [x6, x0, lsl #2]
+0x0c  91001000  add  x0, x0, #4
+0x10  65982062  fadda s2, p0, s2, z3.s          (trusted extension T-3)
+0x14  25a51c00  whilelo p0.s, x0, x5
+0x18  54ffff81  b.ne L
+0x1c            (exit; 0x33dc7bc `mov s8, v0.s[1]` in the binary)
```

These are words 2–8 of the co-simulated program `tail` in `tests/fp_cosim/progs.txt` (whose first
word, `mov x0, #0` = `0xd2800000`, is the binary's `0x33dc794`; the binary's `0x33dc798`/`0x33dc79c`
compute `x6`/`x5` and are ordinary non-SVE instructions for ProofLib).

## Statement (`SveTailBlock`)

For any program, any `OsExt`/`VmExt`, every state `s` with `TailPre s base xs acc p`:
`.Running`, `pc = base`, **`VL = 128`** (`s.sve.vlLen = 0`), the 7 words fetched at `base`,
`x0 = 0`, `x5 = n = |xs| ≤ 8`, `x6 = p`, the `4n` bytes at `p` readable and holding `xs`
(little-endian binary32 words), `s2 = acc`; nothing is assumed about `P0`, `Z3`, `NZCV`:

`StepReachesExt prog (TailPost s base xs acc) s`: every `StepExt` execution stays `.Running`, steps,
and reaches the exit `pc = base + 0x1c` with
* `V2 = zeroExtend 128 (tailFold xs acc).1`: the left fold of AlphaProof's binary32
  `fpAdd fpFormat32 .RNE` over `xs`, starting from `acc`;
* `FPSR = FPSR₀ ||| (tailFold xs acc).2` (the OR of every addition's exception flags);
* `NZCV = 0b0110` (`whilelo` found no active element), `x0 = 4·⌈max(n,1)/4⌉`;
* every other general and SIMD register, `sp`, memory, OS state, `TPIDR_EL0`, the exclusive-failure
  oracle and `DIT` unchanged, and `VL` still 128.

`n ≤ 8` covers the flagship: the scalar remainder after the 2-vector tail is at most 7
(`Kernels/TorchSum/Schedule.lean`, `vecInnerSum`: `vecSize - i < tailIlp = 2`, so `n - 4 i ≤ 7`).
-/

set_option autoImplicit false

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 FPLean.Trusted

/-- The 7 instruction words of the SVE128 tail loop. -/
def tailWords : List (BitVec 32) :=
  [0x25a51fe0#32, 0xd503201f#32, 0xa54040c3#32, 0x91001000#32, 0x65982062#32, 0x25a51c00#32,
    0x54ffff81#32]

/-- `pc` of word `k` of the block at `base`. -/
def pcAt (base : BitVec 64) (k : Nat) : BitVec 64 := base + BitVec.ofNat 64 (4 * k)

/-- The block's words are fetched (aligned, executable, exact) at `base`. -/
def TailCode {VmExt : Type} (m : Mem VmExt) (base : BitVec 64) : Prop :=
  ∀ k (h : k < 7), fetchWord m (pcAt base k) = some (tailWords[k]'(by simp [tailWords]; omega))

/-- One binary32 accumulation step on `(acc, flags)`: AlphaProof's `fpAdd fpFormat32 .RNE`. -/
def addStep (p : BitVec 32 × BitVec 32) (x : BitVec 32) : BitVec 32 × BitVec 32 :=
  ((fpAdd32F p.1 x).1, p.2 ||| (fpAdd32F p.1 x).2)

/-- Left fold of `addStep` over `xs` from `(acc, 0)`: the sum and the OR of the flags. -/
def tailFold (xs : List (BitVec 32)) (acc : BitVec 32) : BitVec 32 × BitVec 32 :=
  xs.foldl addStep (acc, 0#32)

/-- Precondition of the tail block. -/
structure TailPre {OsExt VmExt : Type} [VmMeta VmExt] (s : CpuState OsExt VmExt) (base : BitVec 64)
    (xs : List (BitVec 32)) (acc : BitVec 32) (p : BitVec 64) : Prop where
  run : s.status = .Running
  pc : s.pc = base
  vl : s.sve.vlLen = 0#4
  code : TailCode s.mem base
  x0 : s.regs.read 0#5 = 0#64
  x5 : s.regs.read 5#5 = BitVec.ofNat 64 xs.length
  x6 : s.regs.read 6#5 = p
  len : xs.length ≤ 8
  data : ∀ i (h : i < xs.length), s.mem.canRead (p + BitVec.ofNat 64 (4 * i)) 4 = true ∧
    s.mem.read32 (p + BitVec.ofNat 64 (4 * i)) = xs[i]
  s2 : s.readVReg32 2#5 = acc

/-- Final `x0`: 4 per loop iteration (`1` iteration for `n ≤ 4`, `2` for `5 ≤ n ≤ 8`). -/
def tailX0 (n : Nat) : BitVec 64 := if n ≤ 4 then 4#64 else 8#64

/-- Postcondition of the tail block (exit state `t`, entry state `s`). -/
def TailPost {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (base : BitVec 64)
    (xs : List (BitVec 32)) (acc : BitVec 32) (t : CpuState OsExt VmExt) : Prop :=
  t.status = .Running ∧ t.pc = pcAt base 7 ∧ t.sve.vlLen = 0#4 ∧
  t.mem = s.mem ∧ t.os = s.os ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.exclFails = s.exclFails ∧
  t.dit = s.dit ∧ t.sp = s.sp ∧
  t.vregs.read 2#5 = (tailFold xs acc).1.zeroExtend 128 ∧
  t.fpsr = s.fpsr ||| (tailFold xs acc).2 ∧
  t.pstate = { n := false, z := true, c := true, v := false } ∧
  t.regs.read 0#5 = tailX0 xs.length ∧
  (∀ i, i ≠ 0#5 → t.regs.read i = s.regs.read i) ∧
  (∀ i, i ≠ 2#5 → i ≠ 3#5 → t.vregs.read i = s.vregs.read i)

/-- **The SVE128 tail block, full state.** -/
def SveTailBlock : Prop :=
  ∀ {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (s : CpuState OsExt VmExt)
    (base : BitVec 64) (xs : List (BitVec 32)) (acc : BitVec 32) (p : BitVec 64),
    TailPre s base xs acc p → StepReachesExt prog (TailPost s base xs acc) s

end FPLean.Spikes.SveTail
