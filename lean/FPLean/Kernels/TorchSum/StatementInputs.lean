-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import FPLean.Kernels.TorchSum.SpecV2

/-!
# Definitions that headline statements mention (pinned)

The statements of some headline theorems (`ci/audit_required.txt`) mention, besides the contract
vocabulary, a predicate and concrete witness inputs. Their meaning is part of what the theorem says,
so they live in this STATUS-headed, hashed file (`ci/statements.sha256`) rather than in the proof
files. Moved here unchanged in round 3 (review items B11 / R3-5) from
`Proofs/SpecialV2_1.lean` (`NoUFC`), `Proofs/MutantsV2.lean` (`wZeros`, `wSNaN`, `wMax`,
`wNegZeros`), `Proofs/WitnessV2.lean` (`wInf`) and `Proofs/BudgetCounterexample.lean` (`s10b`,
`s10x`). Names and namespace are unchanged.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open Arm64

/-- `f` has the `UFC` bit clear. -/
def NoUFC (f : BitVec 32) : Prop := f &&& fpsrUFC = 0#32

/-- `[+∞, +0, +0, +0]`. -/
def wInf : ℕ → BitVec 32 := V2.xsFun [V2.posInf32, 0#32, 0#32, 0#32]

/-- `[+0, +0, +0, +0]`. -/
def wZeros : ℕ → BitVec 32 := V2.xsFun [0#32, 0#32, 0#32, 0#32]

/-- `[sNaN 0x7F800001, +0, +0, +0]`. -/
def wSNaN : ℕ → BitVec 32 := V2.xsFun [0x7F800001#32, 0#32, 0#32, 0#32]

/-- `[+∞, maxFinite, +0, +0]`. -/
def wMax : ℕ → BitVec 32 := V2.xsFun [V2.posInf32, 0x7F7FFFFF#32, 0#32, 0#32]

/-- `[-0, -0, -0, -0]`. -/
def wNegZeros : ℕ → BitVec 32 :=
  V2.xsFun [0x80000000#32, 0x80000000#32, 0x80000000#32, 0x80000000#32]

/-- Astra's S10 input element `b = 0x33800001` (`1 + 2^-23` times `2^-24`). -/
def s10b : BitVec 32 := 0x33800001#32

/-- Astra's S10 input `x = [1, b, b, b]` (with `o = b`). -/
def s10x : ℕ → BitVec 32 := V2.xsFun [0x3F800000#32, s10b, s10b, s10b]

end FPLean.TorchSum
