-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Sum.SpecModel

/-!
# IEEE reference model for the NEON `vsum` spike (part of the proposed T1 statement)

C source (`kernels/spike_vsum/vsum.c`):
```
float32x4_t acc = vdupq_n_f32(0); size_t i = 0;
for (; i + 4 <= n; i += 4) acc = vaddq_f32(acc, vld1q_f32(x + i));
float s = ((acc[0] + acc[1]) + acc[2]) + acc[3];
for (; i < n; i++) s += x[i];
return s;
```

All additions are binary32 round-to-nearest-even `fpAdd fpFormat32 .RNE` (AlphaProof's scalar `FADD`
function; `FPCR = 0`). `k = n / 4` chunks are accumulated lane-wise into four accumulators starting
from `+0` (lane `e` adds `x[4j+e]`, `j = 0..k-1`), the lanes are folded, and the `n mod 4` remaining
elements are added left to right.

**Operand order of the lane fold.** The model follows the binary, not the C text: clang emits
`faddp s1,v0.2s` (`p = l0 + l1`), `fadd s1,s2,s1` (`q = l2 + p`), `fadd s0,s0,s1` (`r = l3 + q`), i.e.
the C additions with *commuted operands*. IEEE addition is commutative on values, and here also on
bits except when both operands are NaN: then Arm returns the (quieted) first operand, so the payload
differs (LLVM treats `fadd` as commutative because NaN payloads are unspecified in IR). The qemu sanity
check (`tests/spikes/run_qemu_sanity.sh`) confirms the binary order and counts the cases where the
C operand order would differ.

`vsumFlags xs` is the OR of the FPSR cumulative exception flags of every `fpAdd` performed.
-/

set_option autoImplicit false

namespace FPLean.Spikes.VSum

open AsmCore Arm64 FPLean.Spikes.Sum

/-- Binary32 RNE addition with its FPSR flags. -/
def add32 (a b : BitVec 32) : BitVec 32 × BitVec 32 := fpAdd fpFormat32 .RNE a b

/-- Four lane accumulators and the accumulated FPSR flags. -/
structure Acc where
  l0 : BitVec 32
  l1 : BitVec 32
  l2 : BitVec 32
  l3 : BitVec 32
  flags : BitVec 32

/-- `+0` in every lane, no flags. -/
def Acc.zero : Acc := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩

/-- Chunk `j`: lane `e` becomes `l_e + x[4j+e]` (vector `FADD .4S`, accumulator first). -/
def chunkStep (xs : List (BitVec 32)) (a : Acc) (j : Nat) : Acc :=
  let r0 := add32 a.l0 (xs.getD (4 * j) 0#32)
  let r1 := add32 a.l1 (xs.getD (4 * j + 1) 0#32)
  let r2 := add32 a.l2 (xs.getD (4 * j + 2) 0#32)
  let r3 := add32 a.l3 (xs.getD (4 * j + 3) 0#32)
  ⟨r0.1, r1.1, r2.1, r3.1, a.flags ||| (r0.2 ||| r1.2 ||| r2.2 ||| r3.2)⟩

/-- Lane accumulators after the first `k` chunks. -/
def laneAcc (xs : List (BitVec 32)) (k : Nat) : Acc :=
  (List.range k).foldl (chunkStep xs) Acc.zero

/-- Lane fold in the binary's operand order: `l3 + (l2 + (l0 + l1))`; result and flags. -/
def laneFold (a : Acc) : BitVec 32 × BitVec 32 :=
  let p := add32 a.l0 a.l1
  let q := add32 a.l2 p.1
  let r := add32 a.l3 q.1
  (r.1, a.flags ||| p.2 ||| q.2 ||| r.2)

/-- Full model: lane accumulation over `n / 4` chunks, lane fold, then the scalar tail
    `x[4(n/4)] .. x[n-1]` left to right (`sumStep`: `s + x`, accumulator first). -/
def vsumFull (xs : List (BitVec 32)) : BitVec 32 × BitVec 32 :=
  (xs.drop (4 * (xs.length / 4))).foldl sumStep (laneFold (laneAcc xs (xs.length / 4)))

/-- IEEE result of `vsum`. -/
def vsumModel (xs : List (BitVec 32)) : BitVec 32 := (vsumFull xs).1

/-- OR of the FPSR flags raised along `vsumModel xs`. -/
def vsumFlags (xs : List (BitVec 32)) : BitVec 32 := (vsumFull xs).2

end FPLean.Spikes.VSum
