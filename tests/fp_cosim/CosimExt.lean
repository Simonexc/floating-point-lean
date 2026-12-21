import FPLean.Trusted.ISAExt
import
FPLean.Kernels.TorchSum.StatementInputs

/-!
# Model side of the FP instruction cosim (`lake exe fp_cosim_model FORM < cases`)

Reads case lines from `gen.c` (`v0w0..v0w3 v1w0..v1w3 v2w0..v2w3 p`), builds a running
`CpuState` with `V0`, `V1`, `V2`, `P1` set (VL = 128, `FPSR = 0`), executes the instruction word of
FORM exactly as `FPLean.Trusted.StepExt` would (our `decodeExt`/`execExt` on the claimed words,
otherwise AlphaProof's `decode`/`execInstPure`), and prints `w0 w1 w2 w3 ffffffff`: the full `V0`
and `FPSR`, the same format as `hw.c` prints on hardware. A non-running result or an unadvanced PC
prints `model-fault …` (always a mismatch). This is an executable test of the trusted model, not a
proof.
-/

open AsmCore Arm64 FPLean.Trusted

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hex8 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- One step of `StepExt` on a running state whose fetched word is `w` (not `SVC`). -/
def stepWord (w : BitVec 32) (s : CpuState Unit Unit) : CpuState Unit Unit :=
  match decodeExt w with
  | some i => execExt i s
  | none =>
    match decode w with
    | some i => execInstPure i s
    | none => { s with status := .Halted }

def wordOf : String → Option (BitVec 32)
  | "fadd_s" => some 0x1e222820#32   -- fadd  s0, s1, s2           (AlphaProof)
  | "fadd_4s" => some 0x4e22d420#32  -- fadd  v0.4s, v1.4s, v2.4s  (extension)
  | "fadda_s" => some 0x65982420#32  -- fadda s0, p1, s0, z1.s     (extension)
  | "faddp_s" => some 0x7e30d820#32  -- faddp s0, v1.2s            (AlphaProof)
  | _ => none

def vec128 (w0 w1 w2 w3 : Nat) : BitVec 128 :=
  BitVec.ofNat 128 (w0 + w1 * 2 ^ 32 + w2 * 2 ^ 64 + w3 * 2 ^ 96)

def runLine (w : BitVec 32) (line : String) : Except String String := do
  let fs := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let ns ← fs.mapM fun f => match parseHex f with
    | some n => .ok n
    | none => .error s!"bad field {f}"
  match ns with
  | [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, p] =>
    let s0 : CpuState Unit Unit := { pc := 0x400000#64, os := () }
    let s0 := s0.writeVReg128 0#5 (vec128 a0 a1 a2 a3)
    let s0 := s0.writeVReg128 1#5 (vec128 b0 b1 b2 b3)
    let s0 := s0.writeVReg128 2#5 (vec128 c0 c1 c2 c3)
    let s0 := s0.writePReg 1#4 (BitVec.ofNat 256 p)
    let s1 := stepWord w s0
    let ok := match s1.status with | .Running => s1.pc == s0.pc + 4#64 | _ => false
    if !ok then return "model-fault"
    let v := (s1.readVReg128 0#5).toNat
    let lane (k : Nat) := hex8 ((v / 2 ^ (32 * k)) % 2 ^ 32)
    return s!"{lane 0} {lane 1} {lane 2} {lane 3} {hex8 s1.fpsr.toNat}"
  | _ => .error s!"bad line: {line}"

partial def loop (w : BitVec 32) (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match runLine w line with
  | .ok r => o.putStrLn r
  | .error e => throw (IO.userError e)
  loop w h o

def main (args : List String) : IO UInt32 := do
  match args with
  | [form] =>
    match wordOf form with
    | some w => loop w (← IO.getStdin) (← IO.getStdout); return 0
    | none => IO.eprintln s!"unknown form {form}"; return 2
  | _ => IO.eprintln "usage: fp_cosim_model FORM < cases"; return 2
