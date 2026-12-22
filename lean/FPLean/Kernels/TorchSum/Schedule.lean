-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import Arm64.Trusted.ISA.Float

/-!
# Schedule model (L1) of `torch.sum` on a contiguous 1-D float32 tensor

Versioned L1 model (proposed; not yet reviewed or approved by the owner). Source: PyTorch commit `3136e671b6655d0fc6b0ac390914ce030fdb473c`
(torch 2.16.0), `aten/src/ATen/native/cpu/SumKernel.cpp` (cited as `SK:<line>`); the derivation of
the call path is in `reports/phase0/l1_model.md`.

Scope: `torch.sum(x)` for a contiguous 1-D float32 tensor `x` of length `n`, one thread
(`TensorIteratorBase::parallel_reduce` then makes exactly one call of the `loop` lambda with
`size0 = n`, `size1 = 1`), default FPCR. The model gives the exact order of the float additions as a
`SumTree` over input positions `0 … n-1` (`schedule`), evaluated with AlphaProof Code's
`fpAdd fpFormat32 .RNE` (`SumTree.eval`). Operand order (`a += b` is `add a b` in source order)
matters only for which NaN payload propagates; the compiler may commute an addition, so a variant
also lists the additions its binary commutes (`Variant.foldSwapped`, `Variant.hsumSwapped`).

Variants (`Variant`): the vector width and the two ILP constants of `vectorized_inner_sum`.
`Variant.neon` (4 lanes, `ilp_factor = 8`, `tail_ilp_factor = 2`) is the aarch64 DEFAULT and SVE128
builds (`VECTOR_WIDTH = 16` unless `CPU_CAPABILITY_SVE256`, `vec_base.h:71-82`; `SK:473-479`).
-/

namespace FPLean.TorchSum

open AsmCore Arm64

/-- Binary32 addition, round to nearest even, default FPCR (AlphaProof Code `FADD`). -/
def add32 (a b : BitVec 32) : BitVec 32 := (fpAdd fpFormat32 .RNE a b).1

/-- The order of additions: `zero` is a `+0.0f` constant, `leaf i` is input element `i`,
`add l r` is the binary32 addition `l + r` (left operand first). -/
inductive SumTree where
  | zero
  | leaf (i : Nat)
  | add (l r : SumTree)
  deriving Repr, Inhabited, BEq

namespace SumTree

/-- Evaluate with binary32 addition; `x i` is the bit pattern of element `i`. -/
def eval (x : Nat → BitVec 32) : SumTree → BitVec 32
  | zero => 0#32
  | leaf i => x i
  | add l r => add32 (eval x l) (eval x r)

/-- Addition depth: the longest chain of additions from a leaf (or `zero`) to the root. -/
def depth : SumTree → Nat
  | zero => 0
  | leaf _ => 0
  | add l r => max l.depth r.depth + 1

/-- Whether the tree reads any input (a tree without leaves evaluates to `+0.0f`). -/
def hasLeaf : SumTree → Bool
  | zero => false
  | leaf _ => true
  | add l r => l.hasLeaf || r.hasLeaf

/-- Depth not counting additions where one operand reads no input (an exact `+0.0f`; such an addition
is exact up to the sign of zero, so an error analysis may skip it). -/
def depthNZ : SumTree → Nat
  | zero => 0
  | leaf _ => 0
  | add l r =>
    if !l.hasLeaf then r.depthNZ
    else if !r.hasLeaf then l.depthNZ
    else max l.depthNZ r.depthNZ + 1

/-- Number of `add` nodes. -/
def numAdds : SumTree → Nat
  | zero => 0
  | leaf _ => 0
  | add l r => l.numAdds + r.numAdds + 1

/-- Input positions read, left to right (each `i < n` must occur exactly once). -/
def leaves : SumTree → List Nat
  | zero => []
  | leaf i => [i]
  | add l r => l.leaves ++ r.leaves

end SumTree

/-! ## Variants -/

/-- The compile-time constants of `vectorized_inner_sum` for one CPU capability. -/
structure Variant where
  /-- `Vectorized<float>::size()`. -/
  lanes : Nat
  /-- `ilp_factor` (`SK:474`/`SK:477`): vector accumulators in the cascade. -/
  ilp : Nat
  /-- `tail_ilp_factor` (`SK:475`/`SK:478`): vectors per step of the vector tail; divides `ilp`. -/
  tailIlp : Nat
  /-- Pairs `(k, h)` whose fold step `ps[h] += ps[k + h]` (SK:500) the binary computes as
  `ps[k + h] + ps[h]` (all lanes). Empty means source order. -/
  foldSwapped : List (Nat × Nat) := []
  /-- Indices `c` of `partials` (SK:513-515) whose `final_acc += partials[c]` the binary computes as
  `partials[c] + final_acc`. Empty means source order. -/
  hsumSwapped : List Nat := []
  deriving Repr, DecidableEq

/-- aarch64 DEFAULT and SVE128 (`__aarch64__ && !CPU_CAPABILITY_SVE256`): NEON 4 x float32,
source operand order. -/
def Variant.neon : Variant := ⟨4, 8, 2, [], []⟩
/-- The torch 2.16.0 aarch64 wheel's DEFAULT and SVE128 `vectorized_inner_sum<float>` binaries:
`Variant.neon` with the operand order of the compiled code (`kernels/torch_sum/wheel/vis_float_*.s`):
`ps[1] += ps[3]` is `fadd v3, v5, v3` (DEFAULT `0x4fc2ac0`, SVE128 `0x33dc76c`), and lanes 1-3 of
each accumulator are added as `fadd s, lane, acc` (DEFAULT `0x4fc2b20..0x4fc2b40`); every other
addition, including `*out += final_acc` (`fadd s0, s3, s0`, `s3 = *out`), is in source order. -/
def Variant.neonWheel : Variant := { Variant.neon with foldSwapped := [(2, 1)], hsumSwapped := [1, 2, 3, 5, 6, 7] }
/-- aarch64 SVE256 (not selected on 128-bit SVE hardware). -/
def Variant.sve256 : Variant := ⟨8, 4, 1, [], []⟩
/-- x86-64 AVX2, used only to sanity-check the model against an x86 wheel. (The AVX512 build
registers `nullptr` for `sum_stub` (`DispatchStub.h:502-503`), so AVX512 machines run this kernel.) -/
def Variant.avx2 : Variant := ⟨8, 4, 1, [], []⟩

/-! ## `multi_row_sum` (SK:374-439)

`multi_row_sum<T, nrows>` sums `size` rows of `nrows` independent accumulators. In both uses here a
row is `w` consecutive input elements, so row `r`, column `c` is element `r * w + c`:
- `vectorized_inner_sum` uses `nrows = ilp` vectors of `lanes` lanes. Vector ops are lane-wise, so this
  is `w = ilp * lanes` scalar columns, column `k * lanes + l` being lane `l` of accumulator `k`.
- `row_sum` (scalar path) uses `nrows = 4` scalars, `w = 4`.
-/

/-- `utils::CeilLog2` (`cpu/utils.h:137-143`): `1` for `x ≤ 2`, else `bit_width (x - 1)`. -/
def ceilLog2 (x : Nat) : Nat := if x ≤ 2 then 1 else Nat.log2 (x - 1) + 1

/-- `num_levels` (SK:380). -/
def numLevels : Nat := 4

/-- `level_power = max(4, CeilLog2(size) / num_levels)` (SK:382-383). -/
def levelPower (size : Nat) : Nat := max 4 (ceilLog2 size / numLevels)

/-- A row of `w` zero accumulators. -/
def zeros (w : Nat) : List SumTree := List.replicate w .zero

/-- Lane-wise `a[k] += b[k]`. -/
def addVec (a b : List SumTree) : List SumTree := List.zipWith .add a b

/-- Input row `r` of width `w`. -/
def rowLeaves (w r : Nat) : List SumTree := (List.range w).map fun c => .leaf (r * w + c)

/-- Add rows `r, r+1, …, r+count-1` into `acc`, one row at a time (SK:394-402 and SK:420-428). -/
def addRows (w : Nat) (acc : List SumTree) (r : Nat) : (count : Nat) → List SumTree
  | 0 => acc
  | count + 1 => addRows w (addVec acc (rowLeaves w r)) (r + 1) count

/-- The four accumulator levels `acc[0..3]` (SK:387-390). -/
structure Levels where
  l0 : List SumTree
  l1 : List SumTree
  l2 : List SumTree
  l3 : List SumTree

/-- Promotion after a block, with `i` the number of rows consumed so far (SK:404-417): for
`j = 1, 2, 3`: `acc[j] += acc[j-1]; acc[j-1] = 0`, stopping after `j` if
`i & (level_mask << (j * level_power)) != 0`. -/
def promote (w lp i : Nat) (a : Levels) : Levels :=
  let mask := 2 ^ lp - 1
  let a := { a with l1 := addVec a.l1 a.l0, l0 := zeros w }
  if i &&& (mask <<< lp) ≠ 0 then a else
  let a := { a with l2 := addVec a.l2 a.l1, l1 := zeros w }
  if i &&& (mask <<< (2 * lp)) ≠ 0 then a else
  { a with l3 := addVec a.l3 a.l2, l2 := zeros w }

/-- Main loop over full blocks of `2 ^ lp` rows (SK:393-418); `b` is the index of the next block,
`count` the number of blocks left. -/
def blocks (w lp : Nat) (a : Levels) (b : Nat) : (count : Nat) → Levels
  | 0 => a
  | count + 1 =>
    let a := { a with l0 := addRows w a.l0 (b * 2 ^ lp) (2 ^ lp) }
    blocks w lp (promote w lp ((b + 1) * 2 ^ lp) a) (b + 1) count

/-- `multi_row_sum` on `size` rows of width `w`: the `w` column sums. -/
def multiRowSum (w size : Nat) : List SumTree :=
  let lp := levelPower size
  let nb := size / 2 ^ lp
  let a := blocks w lp ⟨zeros w, zeros w, zeros w, zeros w⟩ 0 nb
  -- leftover rows into level 0 (SK:420-428)
  let l0 := addRows w a.l0 (nb * 2 ^ lp) (size - nb * 2 ^ lp)
  -- `acc[0] += acc[j]` for j = 1, 2, 3 (SK:430-437)
  addVec (addVec (addVec l0 a.l1) a.l2) a.l3

/-! ## The two inner-sum paths -/

/-- `acc = acc + x[i]` for `i = lo, …, lo + count - 1`, sequentially. -/
def addSeq (acc : SumTree) (lo : Nat) : (count : Nat) → SumTree
  | 0 => acc
  | count + 1 => addSeq (.add acc (.leaf lo)) (lo + 1) count

/-- `acc = acc + t` for each `t` in order. -/
def addAll (acc : SumTree) (ts : List SumTree) : SumTree := ts.foldl .add acc

/-- `a + b`, or `b + a` if `swap`. -/
def addOrd (swap : Bool) (a b : SumTree) : SumTree := if swap then .add b a else .add a b

/-- Scalar `row_sum<float>` (SK:441-460), `ilp_factor = 4`: used when `size0 < lanes` (SK:653).
(For `size1 = 1` both `scalar_inner_sum` and `scalar_outer_sum` reduce to one `row_sum` call.) -/
def rowSum (n : Nat) : SumTree :=
  let sizeIlp := n / 4
  match multiRowSum 4 sizeIlp with
  | p0 :: ps => addAll (addSeq p0 (sizeIlp * 4) (n - sizeIlp * 4)) ps
  | [] => .zero -- unreachable: `multiRowSum 4 _` has length 4

/-- Add `x[base + c]` to `ps[c]` for `c < m`, keeping the other columns (one tail step, SK:493-495). -/
def addPrefix (ps : List SumTree) (m base : Nat) : List SumTree :=
  addVec (ps.take m) ((List.range m).map fun c => .leaf (base + c)) ++ ps.drop m

/-- Vector tail (SK:491-496): steps `t = 0 … count-1` add vectors `i, …, i + tailIlp - 1`,
`i = i0 + t * tailIlp`, into accumulators `0 … tailIlp-1`. -/
def vecTail (v : Variant) (ps : List SumTree) (i0 : Nat) : (count : Nat) → List SumTree
  | 0 => ps
  | count + 1 =>
    vecTail v (addPrefix ps (v.tailIlp * v.lanes) (i0 * v.lanes)) (i0 + v.tailIlp) count

/-- Accumulator fold (SK:498-502): for `k = T, 2T, … < ilp`: `ps[h] += ps[k + h]`, `h < T`
(as columns: `ps[c] += ps[k * lanes + c]` for `c < T * lanes`, `h = c / lanes`). -/
def foldAcc (v : Variant) (ps : List SumTree) : List SumTree :=
  let m := v.tailIlp * v.lanes
  ((List.range ((v.ilp - 1) / v.tailIlp)).map fun j => (j + 1) * v.tailIlp).foldl
    (fun ps k =>
      (List.range m).zipWith
        (fun c (ab : SumTree × SumTree) =>
          addOrd ((k, c / v.lanes) ∈ v.foldSwapped) ab.1 ab.2)
        ((ps.take m).zip ((ps.drop (k * v.lanes)).take m)) ++ ps.drop m) ps

/-- `vectorized_inner_sum` for one row of `n ≥ lanes` elements (SK:462-517): the value of
`final_acc` stored at SK:516. -/
def vecInnerSum (v : Variant) (n : Nat) : SumTree :=
  let vecSize := n / v.lanes
  let sizeIlp := vecSize / v.ilp
  let ps := multiRowSum (v.ilp * v.lanes) sizeIlp
  let i0 := sizeIlp * v.ilp
  let nTail := (vecSize - i0) / v.tailIlp
  let ps := vecTail v ps i0 nTail
  let i := i0 + nTail * v.tailIlp
  let ps := foldAcc v ps
  -- `final_acc = 0`, scalar tail (SK:504-507)
  let fa := addSeq .zero (i * v.lanes) (n - i * v.lanes)
  -- horizontal reduction of accumulators `0 … T-1`, lanes in order (SK:509-515)
  ((ps.take (v.tailIlp * v.lanes)).zip (List.range (v.tailIlp * v.lanes))).foldl
    (fun fa (p, c) => addOrd (c ∈ v.hsumSwapped) fa p) fa

/-- The schedule of `torch.sum(x)`, `x` contiguous 1-D float32 of length `n`, one thread.
`n = 0`: `result.zero_()` (`ReduceOps.cpp:1311`). Otherwise the output is filled with `+0`
(SK:707) and the loop stores `*out += inner` (SK:313). -/
def schedule (v : Variant) (n : Nat) : SumTree :=
  if n = 0 then .zero
  else .add .zero (if n < v.lanes then rowSum n else vecInnerSum v n)

/-- The model's result for input bits `x 0, …, x (n-1)`. -/
def torchSum (v : Variant) (n : Nat) (x : Nat → BitVec 32) : BitVec 32 :=
  (schedule v n).eval x

end FPLean.TorchSum
