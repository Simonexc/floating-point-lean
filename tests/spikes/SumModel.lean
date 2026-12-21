import FPLean.Spikes.Sum.SpecModel
/-! Model side of the sum spike sanity check (run with `lake env lean --run`, after
`lake build FPLean.Spikes.Sum.SpecModel`). Reads 'n x0 .. x{n-1}' lines; prints 'rrrrrrrr ff' =
`sumModel xs` and `sumFlags xs` (FPSR[7:0] starting from 0): the exact definitions used in the
proposed T1 statement. Executable test, not a proof. -/
open AsmCore Arm64 FPLean.Spikes.Sum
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
  | _ :: xs =>
    let vs := xs.map fun x => BitVec.ofNat 32 ((parseHex x).getD 0)
    let r := sumModel vs
    let f := sumFlags vs
    IO.println s!"{hex 8 r.toNat} {hex 2 (f.toNat % 256)}"
  | [] => throw (IO.userError "bad line")
  loop h
def main : IO Unit := do loop (← IO.getStdin)
