import FPLean.Kernels.TorchSum.Schedule

/-!
# Model side of the `torch.sum` conformance test

`torchsum_model [--variant neon-wheel|neon|sve256|avx2] [--check]` reads cases on stdin, one per line:
`tag n h0 h1 … h(n-1)` (hex binary32 bit patterns), and prints one line per case: the 8-hex-digit
result bits of `FPLean.TorchSum.torchSum`. With `--check` it also verifies that every schedule reads
each input position exactly once.

`torchsum_model --depth [--variant v] n1 n2 …` prints `n depth depthNZ numAdds` per `n`.

This is an executable test of the schedule model, not a proof.
-/

open FPLean.TorchSum

def variantOf : String → Option Variant
  | "neon" => some .neon
  | "neon-wheel" | "default" | "sve128" => some .neonWheel
  | "sve256" => some .sve256
  | "avx2" | "avx512" => some .avx2
  | _ => none

def hexDigit (b : UInt8) : Option UInt32 :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48).toUInt32
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87).toUInt32
  else if 65 ≤ b ∧ b ≤ 70 then some (b - 55).toUInt32
  else none

/-- Split a line into whitespace-separated tokens: the tag, `n`, and the words parsed as hex. -/
def parseLine (s : ByteArray) : Except String (String × Nat × Array UInt32) := Id.run do
  let mut toks : Array (Nat × Nat) := #[]  -- only first two token spans
  let mut words : Array UInt32 := #[]
  let mut i := 0
  let mut tokIdx := 0
  while i < s.size do
    -- skip whitespace
    if s[i]! == 32 || s[i]! == 10 || s[i]! == 13 || s[i]! == 9 then
      i := i + 1
      continue
    let start := i
    let mut acc : UInt32 := 0
    let mut ok := true
    while i < s.size && !(s[i]! == 32 || s[i]! == 10 || s[i]! == 13 || s[i]! == 9) do
      if tokIdx ≥ 2 then
        match hexDigit s[i]! with
        | some d => acc := acc * 16 + d
        | none => ok := false
      i := i + 1
    if tokIdx < 2 then
      toks := toks.push (start, i)
    else
      if !ok || i - start ≠ 8 then return .error s!"bad hex word at byte {start}"
      words := words.push acc
    tokIdx := tokIdx + 1
  if toks.size < 2 then return .error "missing tag or n"
  let tag := String.fromUTF8! (s.extract toks[0]!.1 toks[0]!.2)
  let nStr := String.fromUTF8! (s.extract toks[1]!.1 toks[1]!.2)
  match nStr.toNat? with
  | none => return .error s!"bad n: {nStr}"
  | some n =>
    if n ≠ words.size then return .error s!"n = {n} but {words.size} words"
    return .ok (tag, n, words)

def hex8 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- Each position `0 … n-1` read exactly once. -/
def coversOnce (n : Nat) (t : SumTree) : Bool := Id.run do
  let mut seen := Array.replicate n false
  for i in t.leaves do
    if i ≥ n || seen[i]! then return false
    seen := seen.set! i true
  return seen.all id

partial def loop (v : Variant) (check : Bool) (h : IO.FS.Stream) (out : IO.FS.Stream)
    (lineNo : Nat) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match parseLine line.toUTF8 with
  | .error e => throw (IO.userError s!"line {lineNo}: {e}")
  | .ok (_, n, words) =>
    let t := schedule v n
    if check && !coversOnce n t then
      throw (IO.userError s!"line {lineNo}: schedule for n = {n} does not read each input once")
    let r := t.eval fun i => BitVec.ofNat 32 (words[i]!).toNat
    out.putStrLn (hex8 r.toNat)
  loop v check h out (lineNo + 1)

def main (args : List String) : IO UInt32 := do
  let mut v := Variant.neonWheel
  let mut check := false
  let mut depthMode := false
  let mut ns : Array Nat := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--variant" :: name :: r =>
      match variantOf name with
      | some w => v := w
      | none => throw (IO.userError s!"unknown variant {name}")
      rest := r
    | "--check" :: r => check := true; rest := r
    | "--depth" :: r => depthMode := true; rest := r
    | a :: r =>
      match a.toNat? with
      | some n => ns := ns.push n
      | none => throw (IO.userError s!"bad argument {a}")
      rest := r
    | [] => rest := []
  if depthMode then
    for n in ns do
      let t := schedule v n
      IO.println s!"{n} {t.depth} {t.depthNZ} {t.numAdds}"
    return 0
  loop v check (← IO.getStdin) (← IO.getStdout) 1
  return 0
