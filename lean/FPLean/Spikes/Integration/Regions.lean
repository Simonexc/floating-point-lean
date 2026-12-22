-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Kernels.TorchSum.T1V2
import FPLean.Spikes.Cascade.Spec
import FPLean.Spikes.Body.Loop

/-!
# Integration skeleton: the region hypotheses (`RegionFacts`)

Brief: `tasks/PHASE2_INTEGRATION_SPIKE.md`. Binary: the SVE128 `vectorized_inner_sum<float>`
(`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`, 369 instructions, `0x5c4` bytes at `0x33dc3b0`).
Offsets below are from the function entry.

## How a region hypothesis is stated

Every field of `RegionFacts code` is one `StepReachesExt` fact over one contiguous range of the
code (or a loop inside one range; one exception: `prom` covers the promotion `0x1d0–0x27c` and its
zero-L1 branch `0x484–0x4a4`, a real branch path, as Spike B proved it):

  for every environment `E` with `Env.Valid E`, the entry disjointness `Disj code E` (code, pointer
  array, input, output word and frame apart, as the precondition's `∗` gives them), every state
  `s` with the code and data facts `MemOK code E s.mem` and the range's **entry predicate** at `s`, every run from `s` reaches a
  state `t` with `Keep E s t` (only the 176-byte frame changed in memory; permissions, `x22..x28`
  unchanged) and the range's **exit predicate** at `t`.

Entry and exit predicates (`Cut…`, below) speak about one state: its `pc`, the registers live at that
point, the frame slots, `FPSR = FPSR₀ ||| f` and, as model values, the accumulators
(`Body.accV` of `Schedule` trees). They do not mention `VisT1V2*`, `visSpec`, the call as a whole or
its result. The environment `E` only names the call's inputs (pointers, the input list, `*out`,
the entry values the frame slots must keep); it is the same for every region.

The output word's entry value `*out = o` is not in any cut predicate: the composition carries it
from the function entry through `Keep` (`Compose.MemO`, `seqO`), and only `store` takes it as part
of its entry predicate. No field promises a memory fact that its own entry predicate and `Keep` do
not give.

No model hypotheses: the model equalities with `accSum`/`accFlags` are proved (`ModelValue.lean`,
`ModelFlags.lean`). The headline's conclusion `VisT1V2_SVE128` is an approved statement
(Checkpoint 2, `reports/decisions/2026-12-22-checkpoint2.md`).

## Region table (369 instructions, each covered once)

| Field | Range (offsets) | Instr. | Map item (`reports/phase2_estimate.md` §2) | Spike lemma |
|---|---|---|---|---|
| `pro1` | `0x000–0x0ac` | 44 | prologue | — |
| `pro2` | `0x0b0–0x0c4` | 6 | prologue (large `lp`) | — |
| `pro3` | `0x0c8–0x14c` | 34 | prologue (masks, zero L1–L3) | — |
| `blkEntry` | `0x150–0x17c` | 12 | block entry (spills at `0x158`/`0x15c`) | proved: `Outer.entry_field` |
| `body` | `0x180–0x1c0` | 17 | body (loop, `2^lp` rows) | proved: `Shape.body_field` from `Body.bodyLoop` |
| `reload` | `0x1c4–0x1cc` | 3 | reload (`0x1c4`/`0x1cc`) | proved: `Outer.reload_field` |
| `prom` | `0x1d0–0x27c`, `0x484–0x4a4` | 44 + 9 | promotion + zero-L1 path | proved: `Shape.prom_field` from `Cascade.promoteStep` |
| `blkCount` | `0x280–0x28c` | 4 | block counter | proved: `Outer.count_field` |
| `left1` | `0x290–0x29c` | 4 | leftover setup (L3 swap, `x21` reload) | — |
| `left2` | `0x2a0–0x2a4` | 2 | leftover setup (any leftover rows?) | — |
| `left3` | `0x2a8–0x2d4` | 12 | leftover setup (spills, zero L0) | — |
| `leftLoop` | `0x2d8–0x318` | 17 | leftover loop | (Spike A pattern, other registers) |
| `comb1` | `0x31c–0x320` | 2 | reload | proved: `Small.comb1_field` |
| `comb2` | `0x324–0x394` | 29 | final combine, vector-tail test | — |
| `vtLoop` | `0x398–0x3ac` | 6 | 2-vector loop | — |
| `vtIdx` | `0x3b0` | 1 | 2-vector loop exit | — |
| `fold` | `0x3b4–0x3d4` | 9 | accumulator fold, scalar-tail test | — |
| `sveTail` | `0x3d8–0x408` | 13 | SVE tail | (`Spikes/SveTail`, other entry) |
| `store` | `0x40c–0x464` | 23 | horizontal reduce, `o ⊕ inner`, store, row loop | — |
| `epi` | `0x468–0x480` | 7 | epilogue | proved: `Small.epi_field` |
| `sideSmallN` | `0x4a8–0x50c` | 26 | side path `n < 96` | — |
| `sideLp` | `0x510–0x520` | 5 | side path small `lp` | — |
| `sideNoTail` | `0x524–0x528` | 2 | side path no scalar tail | proved: `Small.noTail_field` |
| `sideNoVt` | `0x52c–0x530` | 2 | side path no vector-tail step | — |
| `sideNoLeft` | `0x534–0x554` | 9 | side path no leftover row | — |
| `sideNoBlk` | `0x558–0x5c0` | 27 | side path no full block | — |

Sum: 44+6+34+12+17+3+53+4+4+2+12+17+2+29+6+1+9+13+23+7+26+5+2+2+9+27 = 369.

## Audit of the open fields (after the review fixes; `comb1` since proved)

Two checks per field: (post) every memory or register fact of the exit predicate follows from the
entry predicate, `Keep` and the instructions; (mem) every memory access is safe under the entry
predicate, `MemOK` and `Disj`. `Mid.slots` is kept by every region that does not write the slot
area `[spF, spF + 0x70)`; the only writers are `pro1` (which creates it) and `store` (whose write
`Disj.out` keeps outside the frame).

* `pro1` — post: saves and constants from `CutEntry`'s registers; `x14`, `x17` from the pointer
  array. mem: `stp` and `str x21` to the frame (`frameRW`); `ldp x14, x17, [x0]` at `0x038` reads the
  pointer array after the `stp` at `0x020`, untouched by it because of `Disj.ptr`.
* `pro2`, `sideLp`, `pro3` — post: register arithmetic on `Ctl` and `x0`. mem: none.
* `left1` — post: L3 swap in registers; `x21 = g21` from `Slots.g21` (saved, `Mid E true`). mem:
  `ldr x21` from the frame.
* `left2`, `sideNoLeft` — post: compare `x0 = r0` with `x7 = m`; zeroing. mem: none.
* `left3` — post: `Spills` are the values it stores. mem: `stp q` to `[spF + 0x70, spF + 0xb0)`
  (frame, outside the slot area).
* `leftLoop` — post: `Spills` from its entry predicate and `Keep` (no stores). mem: loads of rows
  `r0 … m-1` (`MemOK.input`, inside `4 n` bytes).
* `comb1` — post: the four reloaded registers from `Spills`. mem: `ldp q` from the frame.
* `comb2`, `fold`, `sideNoVt` — post: register arithmetic (`x0 = x8`, `x5 = x13 + x9`, `x5 = 4 x0`).
  mem: none.
* `vtLoop` — post: registers. mem: loads of vectors `8 m … 8 m + 2 nT - 1` (inside `4 n` bytes).
* `vtIdx` — post: `x0 = x12 = iv`; this holds also when `nT = 0`, by the 64-bit wrap of
  `x5₀ = q − 2 − 8 m` (then `x12v = 8 m = iv`). mem: none.
* `sveTail` — post: registers only (`CutStore` no longer carries `*out`). mem: predicated `ld1w`
  of elements `4 iv … n-1` (`whilelo`), as `Spikes/SveTail`.
* `store` — post: `*out = o ⊕ r` from its entry `OutIs E s.mem E.o` and the store; `Slots` kept by
  `Disj.out`. mem: `ldr s3, [x14]` and `str s0, [x14]` on the output word (`outRW`).
* `sideSmallN`, `sideNoBlk` — post: zeroing and constants; `sideNoBlk` reloads `x21` from
  `Slots.g21`. mem: `sideNoBlk`'s `ldr x21` from the frame; `sideSmallN` none.

Unreachable code inside a range (the `ret` at `0x008` for `x4 ≤ 0`; the row-loop back edge at
`0x464` for `x4 ≠ 1`) is covered by the range's fact, whose entry predicate excludes it.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade

/-! ## The environment of one call -/

/-- The call's inputs and the entry values the frame must give back. -/
structure Env where
  entry : BitVec 64
  sp0 : BitVec 64
  dataP : BitVec 64
  inP : BitVec 64
  outP : BitVec 64
  xs : List (BitVec 32)
  o : BitVec 32
  fp : BitVec 64
  lr : BitVec 64
  g19 : BitVec 64
  g20 : BitVec 64
  g21 : BitVec 64
  x1 : BitVec 64
  x2 : BitVec 64
  /-- Low 64 bits of `V8 … V15` at entry. -/
  d : Nat → BitVec 64
  fpsr0 : BitVec 32

namespace Env

variable (E : Env)

def n : Nat := E.xs.length
def x : Nat → BitVec 32 := V2.xsFun E.xs
/-- Rows of 32 elements (`⌊n/32⌋`, `x7`). -/
def m : Nat := E.n / 32
/-- Vectors of 4 elements (`⌊n/4⌋`, `x15`). -/
def q : Nat := E.n / 4
def lp : Nat := levelPower E.m
def S : Nat := 2 ^ E.lp
/-- Full blocks. -/
def nb : Nat := E.m / E.S
/-- Vector-tail steps. -/
def nT : Nat := (E.q - 8 * E.m) / 2
/-- Index of the first vector after the vector tail. -/
def iv : Nat := 8 * E.m + 2 * E.nT
/-- The frame base (`sp` after the prologue). -/
def spF : BitVec 64 := E.sp0 - 176#64
def pcOf (off : Nat) : BitVec 64 := E.entry + BitVec.ofNat 64 off
def frame (a : BitVec 64) : Prop := Specs.Dsl.InRegion E.spF 176 a
def out (a : BitVec 64) : Prop := Specs.Dsl.InRegion E.outP 4 a

/-- The input bounds of `V2.visPre`. -/
def Valid : Prop := 4 ≤ E.n ∧ E.n < V2.visMaxN ∧ E.inP.toNat + 4 * E.n ≤ 2 ^ 64

/-- Register values the prologue computes once (`0x00c–0x044`), as the code computes them. -/
def x5₀ : BitVec 64 := BitVec.ofNat 64 E.q - 2#64 - BitVec.ofNat 64 (8 * E.m)
def x13v : BitVec 64 := ((E.x5₀ >>> 1) + BitVec.ofNat 64 (4 * E.m) + 1#64) <<< 5
def x12v : BitVec 64 := (E.x5₀ &&& ~~~1#64) + BitVec.ofNat 64 (8 * E.m + 2)
def x30v : BitVec 64 := 0#64 - BitVec.ofNat 64 (128 * E.m) - E.inP

end Env

/-! ## Memory -/

/-- Code (bytes and placement), pointer array, input and permissions of the output word and the
frame, as `VisT1V2With` and `V2.visPre` give them at entry (`Judgment.lean` derives this). -/
structure MemOK (code : List (BitVec 8)) (E : Env) (mm : Memory) : Prop where
  codeAt : V2.VisCodeAt code E.entry mm
  ptr : ∀ k, k < 16 → (mm.perm (E.dataP + BitVec.ofNat 64 k)).r = true ∧
    mm.metaReadable (E.dataP + BitVec.ofNat 64 k) = true ∧
    mm.read8 (E.dataP + BitVec.ofNat 64 k) = (leBytes64 E.outP ++ leBytes64 E.inP).getD k 0#8
  input : ∀ k, k < 4 * E.n → (mm.perm (E.inP + BitVec.ofNat 64 k)).r = true ∧
    mm.metaReadable (E.inP + BitVec.ofNat 64 k) = true ∧
    mm.read8 (E.inP + BitVec.ofNat 64 k) = (V2.floatBytes E.xs).getD k 0#8
  outRW : ∀ k, k < 4 → mm.perm (E.outP + BitVec.ofNat 64 k) = some Perm.rw ∧
    mm.metaReadable (E.outP + BitVec.ofNat 64 k) = true
  frameRW : ∀ a, E.frame a → mm.perm a = some Perm.rw ∧ mm.metaReadable a = true
  /-- Placement of the code (the hypotheses of `VisT1V2With`). -/
  align : E.entry.toNat % 4 = 0
  place : E.entry.toNat + code.length ≤ 2 ^ 48
  /-- The frame is 16-byte aligned (`AapcsEntry`: `sp` aligned at entry). -/
  spAl : E.spF.toNat % 16 = 0

/-- The output word holds `v`. -/
def OutIs (E : Env) (mm : Memory) (v : BitVec 32) : Prop :=
  ∀ k, k < 4 → mm.read8 (E.outP + BitVec.ofNat 64 k) = (leBytes32 v).getD k 0#8

/-- What a region may change besides registers: bytes of the frame only (`outToo`: and of the
output word); permissions, metadata and `x22..x28` unchanged. -/
structure Keep (E : Env) (outToo : Bool) (s t : State) : Prop where
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  mread : ∀ a, t.mem.metaReadable a = s.mem.metaReadable a
  lazy : ∀ a, t.mem.isLazyFree a = s.mem.isLazyFree a
  bytes : ∀ a, ¬ E.frame a → (outToo = false ∨ ¬ E.out a) → t.mem.read8 a = s.mem.read8 a
  hi : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → t.regs.read i = s.regs.read i

/-- Entry disjointness (from the precondition's separating conjunction): code, pointer array and
input are outside the frame and the output word; the output word is outside the frame. -/
structure Disj (code : List (BitVec 8)) (E : Env) : Prop where
  code : ∀ k, k < code.length → ¬ E.frame (E.entry + BitVec.ofNat 64 k) ∧ ¬ E.out (E.entry + BitVec.ofNat 64 k)
  ptr : ∀ k, k < 16 → ¬ E.frame (E.dataP + BitVec.ofNat 64 k) ∧ ¬ E.out (E.dataP + BitVec.ofNat 64 k)
  input : ∀ k, k < 4 * E.n → ¬ E.frame (E.inP + BitVec.ofNat 64 k) ∧ ¬ E.out (E.inP + BitVec.ofNat 64 k)
  out : ∀ k, k < 4 → ¬ E.frame (E.outP + BitVec.ofNat 64 k)

/-! ## Common parts of the cut predicates -/

/-- The saved registers in the frame (`x21` only on the paths that save it). -/
structure Slots (E : Env) (saved21 : Bool) (mm : Memory) : Prop where
  fp : mm.read64 E.spF = E.fp
  lr : mm.read64 (E.spF + 8#64) = E.lr
  g19 : mm.read64 (E.spF + 0x10#64) = E.g19
  g20 : mm.read64 (E.spF + 0x18#64) = E.g20
  g21 : saved21 = true → mm.read64 (E.spF + 0x20#64) = E.g21
  d : ∀ k, k < 8 → mm.read64 (E.spF + BitVec.ofNat 64 (0x30 + 8 * k)) = E.d k

/-- Registers fixed by the prologue and read until the store. -/
structure Ctl (E : Env) (s : State) : Prop where
  x1 : s.regs.read 1#5 = E.x1
  x2 : s.regs.read 2#5 = E.x2
  x3 : s.regs.read 3#5 = BitVec.ofNat 64 E.n
  x4 : s.regs.read 4#5 = 1#64
  x7 : s.regs.read 7#5 = BitVec.ofNat 64 E.m
  x8 : s.regs.read 8#5 = E.inP + BitVec.ofNat 64 (128 * E.m)
  x9 : s.regs.read 9#5 = E.inP
  x12 : s.regs.read 12#5 = E.x12v
  x13 : s.regs.read 13#5 = E.x13v
  x14 : s.regs.read 14#5 = E.outP
  x15 : s.regs.read 15#5 = BitVec.ofNat 64 E.q
  x16 : s.regs.read 16#5 = 0#64
  x17 : s.regs.read 17#5 = E.inP
  x18 : s.regs.read 18#5 = BitVec.ofNat 64 (8 * E.m)
  x19 : s.regs.read 19#5 = BitVec.ofNat 64 (8 * E.m + 1)
  x30 : s.regs.read 30#5 = E.x30v

/-- Common to every cut after the prologue's frame push and before the store. -/
structure Mid (E : Env) (saved21 : Bool) (f : BitVec 32) (s : State) : Prop where
  run : s.status = .Running
  sp : s.sp = E.spF
  vl : s.sve.vlLen = 0
  fpsr : s.fpsr = E.fpsr0 ||| f
  ctl : Ctl E s
  slots : Slots E saved21 s.mem
  x21 : saved21 = false → s.regs.read 21#5 = E.g21

/-- Accumulator `k < 8` of the 32-column row `row` in register `reg k`, except `k ∈ skip`. -/
def VAt (E : Env) (s : State) (reg : Nat → BitVec 5) (row : List SumTree) (skip : List Nat := []) :
    Prop :=
  ∀ k, k < 8 → k ∉ skip → s.vregs.read (reg k) = accV E.x row k

/-- Register placements: level 3 after the `v10`/`v28` swap at `0x290–0x29c`; level 0 in the
leftover loop; the 8 accumulators after the final combine. -/
def l3RegS (k : Nat) : BitVec 5 := [27#5, 28#5, 26#5, 29#5, 9#5, 31#5, 30#5, 10#5].getD k 0#5
def lfReg (k : Nat) : BitVec 5 := [0#5, 1#5, 4#5, 2#5, 5#5, 6#5, 7#5, 3#5].getD k 0#5
def psReg (k : Nat) : BitVec 5 := [0#5, 3#5, 6#5, 5#5, 7#5, 8#5, 2#5, 1#5].getD k 0#5

/-- The spill slots `[sp + 0x70, sp + 0xb0)` hold `L2[3], L2[6], L2[2], L3[1]` of `a`. -/
def Spills (E : Env) (mm : Memory) (a : Levels) : Prop :=
  mm.read128 (E.spF + 0x70#64) = accV E.x a.l2 3 ∧ mm.read128 (E.spF + 0x80#64) = accV E.x a.l2 6 ∧
    mm.read128 (E.spF + 0x90#64) = accV E.x a.l2 2 ∧ mm.read128 (E.spF + 0xa0#64) = accV E.x a.l3 1

/-- The level lengths and `l0 = 0` at a block head. -/
def LvOK (a : Levels) : Prop :=
  a.l0 = zeros 32 ∧ a.l1.length = 32 ∧ a.l2.length = 32 ∧ a.l3.length = 32

/-- Block-loop control at block `b` (`x0` = first row of the block given separately). -/
structure BlkCtl (E : Env) (b : Nat) (s : State) : Prop where
  x5 : s.regs.read 5#5 = E.inP + BitVec.ofNat 64 (128 * ((b + 1) * E.S))
  x6 : s.regs.read 6#5 = BitVec.ofNat 64 ((b + 1) * E.S)
  x10 : s.regs.read 10#5 = BitVec.ofNat 64 E.S
  x11 : s.regs.read 11#5 = BitVec.ofNat 64 ((E.S - 1) <<< (2 * E.lp))
  x20 : s.regs.read 20#5 = BitVec.ofNat 64 ((E.S - 1) <<< E.lp)
  x21 : s.regs.read 21#5 = BitVec.ofNat 64 (128 * E.S)

/-! ## The cut predicates (one state each) -/

/-- Function entry (as `subroutineOkExt` and `V2.visPre` give it). -/
structure CutEntry (E : Env) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = E.entry
  sp : s.sp = E.sp0
  vl : s.sve.vlLen = 0
  fpsr : s.fpsr = E.fpsr0
  x0 : s.regs.read 0#5 = E.dataP
  x1 : s.regs.read 1#5 = E.x1
  x2 : s.regs.read 2#5 = E.x2
  x3 : s.regs.read 3#5 = BitVec.ofNat 64 E.n
  x4 : s.regs.read 4#5 = 1#64
  x19 : s.regs.read 19#5 = E.g19
  x20 : s.regs.read 20#5 = E.g20
  x21 : s.regs.read 21#5 = E.g21
  x29 : s.regs.read 29#5 = E.fp
  x30 : s.regs.read 30#5 = E.lr
  d : ∀ k, k < 8 → (s.vregs.read (BitVec.ofNat 5 (8 + k))).truncate 64 = E.d k

/-- `0x0c8`: level power set (`x0 = x20 = lp`, `x10 = 2^lp`, `x11 = 2^lp - 1`). -/
def CutLp (E : Env) (s : State) : Prop :=
  s.pc = E.pcOf 0x0c8 ∧ Mid E true 0#32 s ∧ s.regs.read 0#5 = BitVec.ofNat 64 E.lp ∧
    s.regs.read 20#5 = BitVec.ofNat 64 E.lp ∧ s.regs.read 10#5 = BitVec.ofNat 64 E.S ∧
    s.regs.read 11#5 = BitVec.ofNat 64 (E.S - 1)

/-- `0x150`: head of block `b`, levels `a` (L1–L3 in registers), flags `f`. -/
def CutBlk (E : Env) (b : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x150 ∧ Mid E true f s ∧ BlkCtl E b s ∧ s.regs.read 0#5 = BitVec.ofNat 64 (b * E.S) ∧
    LvOK a ∧ (b + 1) * E.S ≤ E.m ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3Reg a.l3

/-- `0x180`: body-loop head of block `b` (L0 zero, spills written). -/
def CutBody (E : Env) (b : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x180 ∧ Mid E true f s ∧ BlkCtl E b s ∧
    s.regs.read 0#5 = E.inP + BitVec.ofNat 64 (128 * (b * E.S)) ∧
    LvOK a ∧ (b + 1) * E.S ≤ E.m ∧ Spills E s.mem a ∧
    (∀ k, k < 8 → s.vregs.read (accReg k) = accV E.x (zeros 32) k) ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3Reg a.l3

/-- Level 0 after the rows of block `b`. -/
def blkRows (E : Env) (b : Nat) (a : Levels) : Levels :=
  { a with l0 := addRows 32 a.l0 (b * E.S) E.S }

/-- `0x1c4`: body-loop exit of block `b` (scratch `V10, V11, V21, V22` clobbered). -/
def CutReload (E : Env) (b : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x1c4 ∧ Mid E true f s ∧ BlkCtl E b s ∧
    s.regs.read 0#5 = E.inP + BitVec.ofNat 64 (128 * ((b + 1) * E.S)) ∧
    LvOK a ∧ (b + 1) * E.S ≤ E.m ∧ Spills E s.mem a ∧
    (∀ k, k < 8 → s.vregs.read (accReg k) = accV E.x (blkRows E b a).l0 k) ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 [2, 3, 6] ∧ VAt E s l3Reg a.l3 [1]

/-- `0x1d0`: promotion entry of block `b` (`x0 = x6 = (b+1)·2^lp`). -/
def CutProm (E : Env) (b : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x1d0 ∧ Mid E true f s ∧ BlkCtl E b s ∧
    s.regs.read 0#5 = BitVec.ofNat 64 ((b + 1) * E.S) ∧ LvOK a ∧ (b + 1) * E.S ≤ E.m ∧
    (∀ k, k < 8 → s.vregs.read (accReg k) = accV E.x (blkRows E b a).l0 k) ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3Reg a.l3

/-- `0x280`: after the promotion of block `b`; `a` are the promoted levels. -/
def CutCount (E : Env) (b : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x280 ∧ Mid E true f s ∧ BlkCtl E b s ∧
    s.regs.read 0#5 = BitVec.ofNat 64 ((b + 1) * E.S) ∧ LvOK a ∧ (b + 1) * E.S ≤ E.m ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3Reg a.l3

/-- `0x290`: block loop done after `b` blocks; levels `a`. -/
def CutBlkDone (E : Env) (b : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x290 ∧ Mid E true f s ∧ s.regs.read 0#5 = BitVec.ofNat 64 (b * E.S) ∧
    LvOK a ∧ b * E.S ≤ E.m ∧ E.m < (b + 1) * E.S ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3Reg a.l3

/-- Leftover phase (`x21` restored, L3 swapped), `r0` rows done, at offset `off`. -/
def CutLeft (E : Env) (off r0 : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf off ∧ Mid E false f s ∧ LvOK a ∧ r0 ≤ E.m ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3RegS a.l3

/-- `0x2d8`: leftover-loop head (`x0` at row `r0`, L0 zero, spills written; L3 swapped, so the
`0xa0` slot holds `L3[1]` from `v28`). -/
def CutLeftLoop (E : Env) (r0 : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  CutLeft E 0x2d8 r0 a f s ∧ r0 < E.m ∧ s.regs.read 0#5 = E.inP + BitVec.ofNat 64 (128 * r0) ∧
    Spills E s.mem a ∧ (∀ k, k < 8 → s.vregs.read (lfReg k) = accV E.x (zeros 32) k)

/-- `0x31c`: leftover-loop exit (scratch `V11, V21, V22, V28` clobbered). -/
def CutComb1 (E : Env) (r0 : Nat) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x31c ∧ Mid E false f s ∧ LvOK a ∧ r0 < E.m ∧ Spills E s.mem a ∧
    (∀ k, k < 8 → s.vregs.read (lfReg k) = accV E.x (addRows 32 (zeros 32) r0 (E.m - r0)) k) ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 [2, 3, 6] ∧ VAt E s l3RegS a.l3 [1]

/-- `0x324`: final-combine entry; `l0` the leftover-filled level 0. -/
def CutComb2 (E : Env) (l0 : List SumTree) (a : Levels) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x324 ∧ Mid E false f s ∧ LvOK a ∧ l0.length = 32 ∧
    (∀ k, k < 8 → s.vregs.read (lfReg k) = accV E.x l0 k) ∧
    VAt E s l1Reg a.l1 ∧ VAt E s l2Reg a.l2 ∧ VAt E s l3RegS a.l3

/-- The final combine `acc[0] += acc[j]`, `j = 1, 2, 3` (`Schedule.multiRowSum`). -/
def combine (l0 : List SumTree) (a : Levels) : List SumTree := addVec (addVec (addVec l0 a.l1) a.l2) a.l3

/-- The 8 accumulators `ps` (32 columns) in `psReg`, at offset `off`; `x0` given separately. -/
def CutPs (E : Env) (off : Nat) (ps : List SumTree) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf off ∧ Mid E false f s ∧ ps.length = 32 ∧ VAt E s psReg ps

/-- `0x398` / `0x52c`: after the combine, vector-tail steps or not. -/
def CutVt (E : Env) (ps : List SumTree) (f : BitVec 32) (s : State) : Prop :=
  CutPs E 0x398 ps f s ∧ 0 < E.nT ∧ s.regs.read 0#5 = E.inP + BitVec.ofNat 64 (128 * E.m) ∧
    s.regs.read 5#5 = E.inP + E.x13v

/-- `0x3b4`: fold entry, `x0` = first vector after the vector tail. -/
def CutFold (E : Env) (ps : List SumTree) (f : BitVec 32) (s : State) : Prop :=
  CutPs E 0x3b4 ps f s ∧ s.regs.read 0#5 = BitVec.ofNat 64 E.iv

/-- `0x3d8` (scalar elements left) / `0x524` (none): `ps[0..1]` in `V0`, `V1`. -/
def CutTail (E : Env) (off : Nat) (ps : List SumTree) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf off ∧ Mid E false f s ∧ ps.length = 32 ∧
    s.vregs.read 0#5 = accV E.x ps 0 ∧ s.vregs.read 1#5 = accV E.x ps 1 ∧
    s.regs.read 0#5 = BitVec.ofNat 64 E.iv ∧ s.regs.read 5#5 = BitVec.ofNat 64 (4 * E.iv)

/-- `0x40c`: store entry: `ps[0..1]` in `V0`, `V1`, the scalar tail `fa` in `S2`. -/
def CutStore (E : Env) (ps : List SumTree) (fa : SumTree) (f : BitVec 32) (s : State) : Prop :=
  s.pc = E.pcOf 0x40c ∧ Mid E false f s ∧ ps.length = 32 ∧
    s.vregs.read 0#5 = accV E.x ps 0 ∧ s.vregs.read 1#5 = accV E.x ps 1 ∧
    (s.vregs.read 2#5).setWidth 32 = fa.eval E.x

/-- `0x468`: epilogue entry; the output word holds `r`. -/
structure CutEpi (E : Env) (r : BitVec 32) (f : BitVec 32) (s : State) : Prop where
  pc : s.pc = E.pcOf 0x468
  run : s.status = .Running
  sp : s.sp = E.spF
  fpsr : s.fpsr = E.fpsr0 ||| f
  slots : Slots E false s.mem
  x21 : s.regs.read 21#5 = E.g21
  out : OutIs E s.mem r

/-- Returned (`pc = lr₀`, `sp = sp₀`) with the callee-saved registers of `E`. -/
structure CutRet (E : Env) (f : BitVec 32) (s : State) : Prop where
  pc : s.pc = E.lr
  run : s.status = .Running
  sp : s.sp = E.sp0
  fpsr : s.fpsr = E.fpsr0 ||| f
  x19 : s.regs.read 19#5 = E.g19
  x20 : s.regs.read 20#5 = E.g20
  x21 : s.regs.read 21#5 = E.g21
  x29 : s.regs.read 29#5 = E.fp
  d : ∀ k, k < 8 → (s.vregs.read (BitVec.ofNat 5 (8 + k))).truncate 64 = E.d k

/-! ## Model terms of the regions (FPSR flags of the additions a region performs) -/

/-- Flags of the top addition of `t` (`0` for a leaf or `zero`). -/
def topFlag (x : Nat → BitVec 32) : SumTree → BitVec 32
  | .add l r => (fpAdd fpFormat32 .RNE (l.eval x) (r.eval x)).2
  | _ => 0#32

/-- OR of `topFlag` over a list of new addition nodes. -/
def addsFlags (x : Nat → BitVec 32) (ts : List SumTree) : BitVec 32 :=
  ts.foldl (fun f t => f ||| topFlag x t) 0#32

/-- Flags of the final combine (`L0 + L1`, then `+ L2`, then `+ L3`, all 32 columns). -/
def combFlags (x : Nat → BitVec 32) (l0 : List SumTree) (a : Levels) : BitVec 32 :=
  addsFlags x (addVec l0 a.l1) ||| addsFlags x (addVec (addVec l0 a.l1) a.l2) |||
    addsFlags x (combine l0 a)

/-- Flags of `cnt` vector-tail steps from vector `i` (columns `0..7` of each step). -/
def vtFlags (x : Nat → BitVec 32) : List SumTree → Nat → Nat → BitVec 32
  | _, _, 0 => 0#32
  | ps, i, cnt + 1 =>
    addsFlags x ((vecTail .neonWheel ps i 1).take 8) ||| vtFlags x (vecTail .neonWheel ps i 1) (i + 2) cnt

/-- One fold step of `Schedule.foldAcc` (`ps[c] += ps[k·4 + c]`, `c < 8`). -/
def foldStep (ps : List SumTree) (k : Nat) : List SumTree :=
  (List.range 8).zipWith
    (fun c (ab : SumTree × SumTree) => addOrd ((k, c / 4) ∈ Variant.neonWheel.foldSwapped) ab.1 ab.2)
    ((ps.take 8).zip ((ps.drop (k * 4)).take 8)) ++ ps.drop 8

/-- Flags of the three fold steps. -/
def foldFlags3 (x : Nat → BitVec 32) (ps : List SumTree) : BitVec 32 :=
  addsFlags x ((foldStep ps 2).take 8) ||| addsFlags x ((foldStep (foldStep ps 2) 4).take 8) |||
    addsFlags x ((foldStep (foldStep (foldStep ps 2) 4) 6).take 8)

/-- Flags of the scalar tail `acc + x[lo] + … + x[lo+cnt-1]`. -/
def seqFlags (x : Nat → BitVec 32) : SumTree → Nat → Nat → BitVec 32
  | _, _, 0 => 0#32
  | acc, lo, cnt + 1 => topFlag x (.add acc (.leaf lo)) ||| seqFlags x (.add acc (.leaf lo)) (lo + 1) cnt

/-- The horizontal reduction of `vecInnerSum` (columns `0..7` of `ps` into `fa`). -/
def hsum (ps : List SumTree) (fa : SumTree) : SumTree :=
  ((ps.take 8).zip (List.range 8)).foldl
    (fun fa (p, c) => addOrd (c ∈ Variant.neonWheel.hsumSwapped) fa p) fa

/-- Flags of the horizontal reduction (each partial result of `hsum`). -/
def hsumFlags (x : Nat → BitVec 32) (ps : List SumTree) (fa : SumTree) : BitVec 32 :=
  addsFlags x ((List.range 8).map fun j => hsum (ps.take (j + 1)) fa)

/-! ## The region hypotheses -/

/-- Shape of every field: from the entry predicate (with the memory facts and the entry
disjointness), every run reaches a state `t` with `Keep` and the exit predicate. -/
def Region (code : List (BitVec 8)) (E : Env) (outToo : Bool) (pre : State → Prop)
    (post : State → Prop) : Prop :=
  ∀ s, E.Valid → Disj code E → MemOK code E s.mem → pre s →
    StepReachesExt Program.pureMem (fun t => Keep E outToo s t ∧ post t) s

/-- **The region hypotheses** for `code` loaded at `E.entry` (table in the module doc). -/
structure RegionFacts (code : List (BitVec 8)) : Prop where
  /-- `0x000–0x0ac`: frame push, saves, `⌊n/4⌋`, `⌊n/32⌋` and the other constants; three exits. -/
  pro1 : ∀ E, Region code E false (CutEntry E) fun t =>
    if E.n ≤ 95 then t.pc = E.pcOf 0x4a8 ∧ Mid E false 0#32 t
    else if ceilLog2 E.m ≤ 19 then t.pc = E.pcOf 0x510 ∧ Mid E true 0#32 t
    else t.pc = E.pcOf 0x0b0 ∧ Mid E true 0#32 t ∧ t.regs.read 0#5 = BitVec.ofNat 64 (ceilLog2 E.m)
  /-- `0x0b0–0x0c4`: `lp = ⌊CeilLog2 m / 4⌋` (large `lp`). -/
  pro2 : ∀ E, Region code E false
    (fun s => s.pc = E.pcOf 0x0b0 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ 19 < ceilLog2 E.m ∧
      s.regs.read 0#5 = BitVec.ofNat 64 (ceilLog2 E.m))
    (CutLp E)
  /-- `0x510–0x520`: `lp = 4` (side path). -/
  sideLp : ∀ E, Region code E false
    (fun s => s.pc = E.pcOf 0x510 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ ceilLog2 E.m ≤ 19) (CutLp E)
  /-- `0x0c8–0x14c`: no full block (`m < 2^lp`), or masks, block pointers and L1–L3 zeroed. -/
  pro3 : ∀ E, Region code E false (fun s => CutLp E s ∧ 95 < E.n) fun t =>
    if E.m < E.S then t.pc = E.pcOf 0x558 ∧ Mid E true 0#32 t
    else CutBlk E 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t
  /-- `0x150–0x17c`: block entry (L0 zeroed, `x0` to the block, spills). -/
  blkEntry : ∀ E b a f, Region code E false (CutBlk E b a f) (CutBody E b a f)
  /-- `0x180–0x1c0`: the body loop over the `2^lp` rows of block `b` (Spike A). -/
  body : ∀ E b a f, Region code E false (CutBody E b a f)
    (CutReload E b a (f ||| loopFlags E.x (zeros 32) (b * E.S) E.S))
  /-- `0x1c4–0x1cc`: reload of the spilled `V10, V11, V21, V22`; `x0 = x6`. -/
  reload : ∀ E b a f, Region code E false (CutReload E b a f) (CutProm E b a f)
  /-- `0x1d0–0x27c` and `0x484–0x4a4`: promotion (Spike B). -/
  prom : ∀ E b a f, Region code E false (CutProm E b a f)
    (CutCount E b (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a))
      (f ||| promFlags E.x E.lp ((b + 1) * E.S) (blkRows E b a)))
  /-- `0x280–0x28c`: next block or done. -/
  blkCount : ∀ E b a f, Region code E false (CutCount E b a f) fun t =>
    if (b + 2) * E.S ≤ E.m then CutBlk E (b + 1) a f t else CutBlkDone E (b + 1) a f t
  /-- `0x290–0x29c`: L3 swap (`v10`/`v28`), `x21` reloaded. -/
  left1 : ∀ E b a f, Region code E false (CutBlkDone E b a f)
    (fun t => CutLeft E 0x2a0 (b * E.S) a f t ∧ t.regs.read 0#5 = BitVec.ofNat 64 (b * E.S))
  /-- `0x2a0–0x2a4`: leftover rows or not. -/
  left2 : ∀ E r0 a f, Region code E false
    (fun s => CutLeft E 0x2a0 r0 a f s ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0) fun t =>
    if r0 < E.m then CutLeft E 0x2a8 r0 a f t ∧ t.regs.read 0#5 = BitVec.ofNat 64 r0
    else CutLeft E 0x534 r0 a f t
  /-- `0x2a8–0x2d4`: leftover-loop setup (spills, L0 zeroed). -/
  left3 : ∀ E r0 a f, Region code E false
    (fun s => CutLeft E 0x2a8 r0 a f s ∧ r0 < E.m ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0)
    (CutLeftLoop E r0 a f)
  /-- `0x2d8–0x318`: the leftover loop, rows `r0 … m-1`. -/
  leftLoop : ∀ E r0 a f, Region code E false (CutLeftLoop E r0 a f)
    (CutComb1 E r0 a (f ||| loopFlags E.x (zeros 32) r0 (E.m - r0)))
  /-- `0x31c–0x320`: reload of `V11, V21, V22, V28`. -/
  comb1 : ∀ E r0 a f, Region code E false (CutComb1 E r0 a f)
    (CutComb2 E (addRows 32 (zeros 32) r0 (E.m - r0)) a f)
  /-- `0x534–0x554`: no leftover row (L0 zeroed). -/
  sideNoLeft : ∀ E r0 a f, Region code E false
    (fun s => CutLeft E 0x534 r0 a f s ∧ r0 = E.m) (CutComb2 E (zeros 32) a f)
  /-- `0x324–0x394`: final combine; vector-tail steps or not. -/
  comb2 : ∀ E l0 a f, Region code E false (CutComb2 E l0 a f) fun t =>
    if 0 < E.nT then CutVt E (combine l0 a) (f ||| combFlags E.x l0 a) t
    else CutPs E 0x52c (combine l0 a) (f ||| combFlags E.x l0 a) t
  /-- `0x398–0x3ac`: the 2-vector loop (`nT` steps). -/
  vtLoop : ∀ E ps f, Region code E false (CutVt E ps f)
    (CutPs E 0x3b0 (vecTail .neonWheel ps (8 * E.m) E.nT) (f ||| vtFlags E.x ps (8 * E.m) E.nT))
  /-- `0x3b0`: `x0 = x12`. -/
  vtIdx : ∀ E ps f, Region code E false (CutPs E 0x3b0 ps f) (CutFold E ps f)
  /-- `0x52c–0x530`: no vector-tail step, `x0 = x18`. -/
  sideNoVt : ∀ E ps f, Region code E false (fun s => CutPs E 0x52c ps f s ∧ E.nT = 0)
    (CutFold E ps f)
  /-- `0x3b4–0x3d4`: accumulator fold; scalar elements left or not. -/
  fold : ∀ E ps f, Region code E false (CutFold E ps f) fun t =>
    if 4 * E.iv < E.n then CutTail E 0x3d8 (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) t
    else CutTail E 0x524 (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) t
  /-- `0x3d8–0x408`: the SVE scalar tail. -/
  sveTail : ∀ E ps f, Region code E false (fun s => CutTail E 0x3d8 ps f s ∧ 4 * E.iv < E.n)
    (CutStore E ps (addSeq .zero (4 * E.iv) (E.n - 4 * E.iv))
      (f ||| seqFlags E.x .zero (4 * E.iv) (E.n - 4 * E.iv)))
  /-- `0x524–0x528`: no scalar tail (`S2 = +0`). -/
  sideNoTail : ∀ E ps f, Region code E false (fun s => CutTail E 0x524 ps f s ∧ E.n ≤ 4 * E.iv)
    (CutStore E ps .zero f)
  /-- `0x40c–0x464`: horizontal reduce, `*out ⊕ inner`, store (`x4 = 1`: no further row). -/
  store : ∀ E ps fa f, Region code E true (fun s => CutStore E ps fa f s ∧ OutIs E s.mem E.o)
    (CutEpi E (add32 E.o ((hsum ps fa).eval E.x))
      (f ||| hsumFlags E.x ps fa ||| (fpAdd fpFormat32 .RNE E.o ((hsum ps fa).eval E.x)).2))
  /-- `0x468–0x480`: restores, frame pop, `ret`. -/
  epi : ∀ E r f, Region code E false (CutEpi E r f) (CutRet E f)
  /-- `0x4a8–0x50c`: `n < 96` (all levels zero, `x0 = 0`). -/
  sideSmallN : ∀ E, Region code E false (fun s => s.pc = E.pcOf 0x4a8 ∧ Mid E false 0#32 s ∧ E.n ≤ 95)
    (fun t => CutLeft E 0x2a0 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t ∧
      t.regs.read 0#5 = 0#64)
  /-- `0x558–0x5c0`: no full block (`m < 2^lp`; levels zero, `x0 = 0`, `x21` reloaded). -/
  sideNoBlk : ∀ E, Region code E false
    (fun s => s.pc = E.pcOf 0x558 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ E.m < E.S)
    (fun t => CutLeft E 0x2a8 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t ∧
      t.regs.read 0#5 = 0#64)

end FPLean.Spikes.Integration
