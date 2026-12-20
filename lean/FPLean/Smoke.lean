import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Arm64.Trusted.ISA.Float

/-!
# Toolchain smoke test

(Results are stated via `BitVec.toNat`: `Decidable` for `=` on `BitVec fpFormat32.width` against a
`BitVec 32` literal is not found by instance search, while `toNat` equality is.)

Checks that Mathlib and the AlphaProof Code AArch64 FP semantics build together on the pinned toolchain,
and that concrete `FADD` evaluation works in the kernel (`decide +kernel`, no native code).
This file is not part of any result; it guards the setup.
-/

namespace FPLean.Smoke

open AsmCore Arm64

/-- `1.0f + 1.0f = 2.0f` under round-to-nearest-even, with no FPSR flags raised. -/
theorem fadd32_one_one :
    (fpAdd fpFormat32 .RNE (0x3f800000#32) (0x3f800000#32)).1.toNat = 0x40000000 ∧
      (fpAdd fpFormat32 .RNE (0x3f800000#32) (0x3f800000#32)).2 = 0#32 := by
  decide +kernel

/-- `+0.0f + -0.0f = +0.0f` under round-to-nearest-even. -/
theorem fadd32_pos_neg_zero :
    (fpAdd fpFormat32 .RNE (0x00000000#32) (0x80000000#32)).1.toNat = 0 := by
  decide +kernel

/-- Mathlib is usable: a trivial real-number fact. -/
theorem real_smoke : (1 : ℝ) + 1 = 2 := by norm_num

end FPLean.Smoke
