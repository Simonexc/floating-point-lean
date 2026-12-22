import FPLean.Kernels.TorchSum.Proofs.SVE128.PinnedCode

/-!
# `pinnedCode`, as Lean evaluates it, against the wheel listing (build-time check)

`tools/checks/pinned_code.py` reads `PinnedCode.lean` as text. This check reads the *evaluated* list, so
it does not depend on how that script tokenises Lean. As in `Spikes/SveTail/Atoms.lean`, `#guard` runs
in the interpreter and leaves no declaration or axiom behind: a build check, not a theorem.
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

private def listing : String := include_str "../../../../../../kernels/torch_sum/wheel/vis_float_SVE128.raw.s"

private def hex (width n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- The start ` addr: word ` of each listing line, built from the bytes. -/
private def linesOf : Nat → List (BitVec 8) → List String
  | _, [] => []
  | a, b0 :: b1 :: b2 :: b3 :: bs => s!" {hex 0 a}: {hex 8 (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).toNat} " :: linesOf (a + 4) bs
  | _, _ => ["bytes left over"]

/-- The listing's instruction lines (all but the symbol line). -/
private def body : List String := ((listing.splitOn "\n").filter (· ≠ "")).drop 1

private def agrees (code : List (BitVec 8)) : Bool :=
  let ls := linesOf 0x33dc3b0 code
  ls.length == body.length && (ls.zip body).all fun (l, b) => b.startsWith l

#guard body.length = 369
#guard agrees pinnedCode
-- the check can fail: one wrong byte, one missing word
#guard !agrees (0x9e#8 :: pinnedCode.drop 1)
#guard !agrees (pinnedCode.take 1472)

end FPLean.Kernels.SVE128
