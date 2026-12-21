import FPLean.Trusted.ISAExt

/-!
# Model side of the program (data-path) cosim (`lake exe prog_cosim_model PROGS_TXT NAME < cases`)

Reads NAME's instruction words from `progs.txt` and case lines from `pgen.c`. For each case builds
a running `CpuState`: V0..V3, X0..X7, SP, P0, P1, NZCV, `FPSR = 0`, VL = 128, and a 128-byte
read-write buffer at `bufBase` (nothing else mapped); pointer registers get `bufBase + offset`.
Then steps the program exactly as `FPLean.Trusted.StepExt` would on these words (our `decodeExt`
/`execExt` on the claimed words, otherwise AlphaProof's `decode`/`execInstPure`), fetching word
`(pc - codeBase) / 4` of the program, until `pc` reaches the end of the program. Prints the same
fields as `phw.c`, or `fault` if the state stops running (or `pc` leaves the program, or fuel
runs out). Executable test of the model, not a proof.
-/

open AsmCore Arm64 FPLean.Trusted

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hexW (width : Nat) (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s

def codeBase : BitVec 64 := 0x400000#64
def bufBase : BitVec 64 := 0x3fffff80#64   -- 128 bytes ending at a page boundary, as on hardware

structure Prog where
  words : Array (BitVec 32)
  ptrs : List String

def findProg (txt : String) (name : String) : Option Prog :=
  (txt.splitOn "\n").findSome? fun line =>
    match (line.splitOn " ").filter (· ≠ "") with
    | nm :: _cases :: ptrs :: ws =>
      if nm == name then
        some { words := (ws.filterMap parseHex).toArray.map (BitVec.ofNat 32)
               ptrs := ptrs.splitOn "," }
      else none
    | _ => none

/-- One `StepExt` step of a running state whose fetched word is `w` (not `SVC`). -/
def stepWord (w : BitVec 32) (s : CpuState Unit Unit) : CpuState Unit Unit :=
  match decodeExt w with
  | some i => execExt i s
  | none =>
    match decode w with
    | some i => execInstPure i s
    | none => { s with status := .Halted }

def runProg (p : Prog) : Nat → CpuState Unit Unit → Option (CpuState Unit Unit)
  | 0, _ => none
  | fuel + 1, s =>
    match s.status with
    | .Running =>
      let off := (s.pc - codeBase).toNat
      if off == 4 * p.words.size then some s
      else if off % 4 != 0 || off > 4 * p.words.size then none
      else runProg p fuel (stepWord p.words[off / 4]! s)
    | _ => none

def vec128 (ws : List Nat) : BitVec 128 :=
  BitVec.ofNat 128 (ws.foldr (fun w acc => w + acc * 2 ^ 32) 0)

def runLine (p : Prog) (line : String) : Except String String := do
  let fs := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let ns ← fs.mapM fun f => match parseHex f with
    | some n => .ok n
    | none => .error s!"bad field {f}"
  unless ns.length == 60 do throw s!"bad line: {line}"
  let a := ns.toArray
  let isPtr (r : String) := p.ptrs.contains r
  let mut s : CpuState Unit Unit := { pc := codeBase, os := () }
  for k in [0:4] do
    s := s.writeVReg128 (BitVec.ofNat 5 k) (vec128 [a[4*k]!, a[4*k+1]!, a[4*k+2]!, a[4*k+3]!])
  for k in [0:8] do
    let v := BitVec.ofNat 64 a[16 + k]!
    s := s.writeReg64 (.gpr (BitVec.ofNat 5 k)) (if isPtr s!"x{k}" then bufBase + v else v)
  if isPtr "sp" then s := { s with sp := bufBase + BitVec.ofNat 64 a[24]! }
  s := s.writePReg 0#4 (BitVec.ofNat 256 a[25]!)
  s := s.writePReg 1#4 (BitVec.ofNat 256 a[26]!)
  s := s.setPState (PState.ofBits4 (BitVec.ofNat 4 a[27]!))
  let mut m : Mem Unit := (Mem.empty : Mem Unit).mapZero bufBase 128
  for k in [0:32] do
    m := m.write32 (bufBase + BitVec.ofNat 64 (4 * k)) (BitVec.ofNat 32 a[28 + k]!)
  s := s.setMem m
  match runProg p 1000 s with
  | none => return "fault"
  | some t =>
    let mut out : Array String := #[]
    for k in [0:4] do
      let v := (t.readVReg128 (BitVec.ofNat 5 k)).toNat
      for j in [0:4] do out := out.push (hexW 8 ((v / 2 ^ (32 * j)) % 2 ^ 32))
    for k in [0:8] do
      let v := t.readReg64 (.gpr (BitVec.ofNat 5 k))
      out := out.push (hexW 16 (if isPtr s!"x{k}" then v - bufBase else v).toNat)
    out := out.push (if isPtr "sp" then hexW 16 (t.sp - bufBase).toNat else "-")
    out := out.push (hexW 4 ((t.readPReg 0#4).toNat % 2 ^ 16))
    out := out.push (hexW 4 ((t.readPReg 1#4).toNat % 2 ^ 16))
    let ps := t.pstate
    out := out.push (hexW 1 ((if ps.n then 8 else 0) + (if ps.z then 4 else 0) +
      (if ps.c then 2 else 0) + (if ps.v then 1 else 0)))
    out := out.push (hexW 8 t.fpsr.toNat)
    for k in [0:32] do
      out := out.push (hexW 8 (t.mem.read32 (bufBase + BitVec.ofNat 64 (4 * k))).toNat)
    return " ".intercalate out.toList

partial def loop (p : Prog) (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match runLine p line with
  | .ok r => o.putStrLn r
  | .error e => throw (IO.userError e)
  loop p h o

def main (args : List String) : IO UInt32 := do
  match args with
  | [progs, name] =>
    match findProg (← IO.FS.readFile progs) name with
    | some p => loop p (← IO.getStdin) (← IO.getStdout); return 0
    | none => IO.eprintln s!"program {name} not found"; return 2
  | _ => IO.eprintln "usage: prog_cosim_model PROGS_TXT NAME < cases"; return 2
-- planted change (gate self-test; reverted in the next commit)
