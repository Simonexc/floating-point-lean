-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Kernels.TorchSum.SpecV2_2

/-!
# Example input for contract v2.2 (evidence)

Moved unchanged from `SpecV2_2.lean` at Checkpoint 1: an example input, not a statement
(`reports/decisions/2026-12-22-checkpoint1.md`, classification question 2).
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2_2

open FPLean.Bridge FPLean.Lemmas FPLean.TorchSum.V2

/-! ## Round-3 example (S13) -/

/-- `[+∞, maxFinite, -1, +0]` (`maxFinite = 0x7F7FFFFF`, `-1 = 0xBF800000`). -/
def astraX : ℕ → BitVec 32 := xsFun [posInf32, 0x7F7FFFFF#32, 0xBF800000#32, 0#32]

end FPLean.TorchSum.V2_2
