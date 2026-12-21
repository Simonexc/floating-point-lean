import FPLean.Lemmas.SumTree
import FPLean.Kernels.TorchSum.Schedule

/-!
# Conversion: `FPLean.TorchSum.SumTree` (L1 schedule model) → generic `SumTree ℕ` (L2)

The two datatypes have the same constructors and the same `eval`/`depth`/`hasLeaf`/`depthNZ`/`leaves`
clauses (`TorchSum.add32 = (fadd32 · ·).1` by definition), so L2 theorems transfer through
`ofTorch` by rewriting with the lemmas below.
-/

namespace FPLean.Lemmas.SumTree

/-- Structural map. -/
def ofTorch : FPLean.TorchSum.SumTree → SumTree ℕ
  | .zero => .zero
  | .leaf i => .leaf i
  | .add l r => .add (ofTorch l) (ofTorch r)

theorem eval_ofTorch (x : ℕ → BitVec 32) :
    ∀ t : FPLean.TorchSum.SumTree, (ofTorch t).eval x = t.eval x
  | .zero => rfl
  | .leaf _ => rfl
  | .add l r => by
    simp only [ofTorch, eval, FPLean.TorchSum.SumTree.eval, eval_ofTorch x l, eval_ofTorch x r]
    rfl

theorem depth_ofTorch : ∀ t : FPLean.TorchSum.SumTree, (ofTorch t).depth = t.depth
  | .zero => rfl
  | .leaf _ => rfl
  | .add l r => by simp [ofTorch, depth, FPLean.TorchSum.SumTree.depth, depth_ofTorch l, depth_ofTorch r]

theorem hasLeaf_ofTorch : ∀ t : FPLean.TorchSum.SumTree, (ofTorch t).hasLeaf = t.hasLeaf
  | .zero => rfl
  | .leaf _ => rfl
  | .add l r => by
    simp [ofTorch, hasLeaf, FPLean.TorchSum.SumTree.hasLeaf, hasLeaf_ofTorch l, hasLeaf_ofTorch r]

theorem depthNZ_ofTorch : ∀ t : FPLean.TorchSum.SumTree, (ofTorch t).depthNZ = t.depthNZ
  | .zero => rfl
  | .leaf _ => rfl
  | .add l r => by
    simp only [ofTorch, depthNZ, FPLean.TorchSum.SumTree.depthNZ, hasLeaf_ofTorch, depthNZ_ofTorch l,
      depthNZ_ofTorch r]

theorem leaves_ofTorch : ∀ t : FPLean.TorchSum.SumTree, (ofTorch t).leaves = t.leaves
  | .zero => rfl
  | .leaf _ => rfl
  | .add l r => by
    simp [ofTorch, leaves, FPLean.TorchSum.SumTree.leaves, leaves_ofTorch l, leaves_ofTorch r]

end FPLean.Lemmas.SumTree
