import FPLean.Spikes.VSum.SpecModel
/-! Model side of the vsum spike sanity check (run with `lake env lean --run`, after
`lake build FPLean.Spikes.VSum.SpecModel`). Reads 'n x0 .. x{n-1}' lines; prints 'rrrrrrrr ff' =
`vsumModel xs` and `vsumFlags xs` (FPSR[7:0] starting from 0): the exact definitions used in the
proposed T1 statement. With argument `corder`, prints instead the variant whose lane fold uses the
C source operand order `((l0 + l1) + l2) + l3` (to measure where the two differ). Executable test,
not a proof. -/
open AsmCore Arm64 FPLean.Spikes.Sum FPLean.Spikes.VSum
def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)
def hex (width : Nat) (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s
def laneFoldC (a : Acc) : BitVec 32 × BitVec 32 :=
  let p := add32 a.l0 a.l1
  let q := add32 p.1 a.l2
  let r := add32 q.1 a.l3
  (r.1, a.flags ||| p.2 ||| q.2 ||| r.2)
def vsumFullC (xs : List (BitVec 32)) : BitVec 32 × BitVec 32 :=
  (xs.drop (4 * (xs.length / 4))).foldl sumStep (laneFoldC (laneAcc xs (xs.length / 4)))
partial def loop (corder : Bool) (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
  | _ :: xs =>
    let vs := xs.map fun x => BitVec.ofNat 32 ((parseHex x).getD 0)
    let (r, f) := if corder then vsumFullC vs else vsumFull vs
    IO.println s!"{hex 8 r.toNat} {hex 2 (f.toNat % 256)}"
  | [] => throw (IO.userError "bad line")
  loop corder h
def main (args : List String) : IO Unit := do loop (args == ["corder"]) (← IO.getStdin)
