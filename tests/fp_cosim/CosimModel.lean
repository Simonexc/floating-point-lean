import Arm64.Trusted.ISA.Float

/-!
# Model side of the FADD cosim

Reads `aaaaaaaa bbbbbbbb` hex lines on stdin and prints `rrrrrrrr ff`: the result bits and FPSR[7:0] of
AlphaProof Code's `fpAdd fpFormat32 .RNE`, in the same format as `fadd32.c` on hardware.
This is an executable test of the trusted model, not a proof.
-/

open AsmCore Arm64

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hex (width : Nat) (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
  | [sa, sb] =>
    match parseHex sa, parseHex sb with
    | some a, some b =>
      let (r, f) := fpAdd fpFormat32 .RNE (BitVec.ofNat _ a) (BitVec.ofNat _ b)
      IO.println s!"{hex 8 r.toNat} {hex 2 (f.toNat % 256)}"
    | _, _ => throw (IO.userError s!"bad line: {line}")
  | _ => throw (IO.userError s!"bad line: {line}")
  loop h

def main : IO Unit := do loop (← IO.getStdin)
