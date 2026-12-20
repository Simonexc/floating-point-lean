"""Check every instruction word of a kernel listing against AlphaProof's Arm64 decoder/evaluator.

Usage: python3 -I tools/wheel/alphaproof_check.py OUT.lean LISTING.raw.s [LISTING.raw.s ...]
then:  lake env lean OUT.lean > result.tsv

For each distinct 32-bit word in the raw-insn listings (llvm-objdump without
--no-show-raw-insn) the generated Lean file prints one TSV line:
  word  form  decode(none|ok)  status-after-execInstPure  (short Instr repr)
on a test state where all memory is mapped rw (bytes = 0x3f, so loaded floats are finite),
GPRs = 0x1000, SP = 0x2000, V/Z registers hold 1.0f lanes, P registers all-true, VL = 128.
A word is "supported" if it decodes and executes without `.Exception`; "decoded-but-rejected"
if it decodes but the evaluator sets `.Exception msg` (msg is printed); "missing" if decode = none.
Branch/ret words are executed too (they only change PC).
"""
import re
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
from insn_forms import shape  # noqa: E402

RAW = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$")


def collect(paths):
    words = {}
    for p in paths:
        for line in open(p):
            m = RAW.match(line)
            if not m:
                continue
            w, mn, ops = m.group(2), m.group(3), m.group(4)
            form = (mn + " " + shape(ops)).strip()
            text = (mn + " " + re.sub(r"\s*<.*$", "", re.sub(r"\s*//.*$", "", ops))).strip()
            words.setdefault(w, (form, text))
    return words


HEADER = r"""import Arm64.Trusted.ISA.Semantics
open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option compiler.extract_closed false

def oneF : BitVec 32 := 0x3f800000#32
def lanes128 : BitVec 128 := oneF ++ oneF ++ oneF ++ oneF

def testState : CpuState Unit Unit := Id.run do
  let mut s : CpuState Unit Unit := { os := () }
  s := { s with mem := Mem.ofFn (fun _ => 0x3f#8) (fun _ => some Perm.rw), sp := 0x2000#64 }
  for i in [0:31] do
    s := s.writeReg64 (.gpr (BitVec.ofNat 5 i)) 0x1000#64
  for i in [0:32] do
    s := s.writeVReg128 (BitVec.ofNat 5 i) lanes128
  for i in [0:16] do
    s := s.writePReg (BitVec.ofNat 4 i) (BitVec.allOnes _)
  return s

def statusStr : ExecStatus → String
  | .Running => "Running"
  | .Halted => "Halted"
  | .Exception m => "Exception: " ++ m
  | _ => "other"

def check (w : BitVec 32) (form text : String) : IO Unit := do
  match decode w with
  | none => IO.println s!"{w.toHex}\t{form}\t{text}\tnone\t-\t{describeUnsupportedWord w}"
  | some i =>
    let s' := execInstPure i testState
    let r := (reprStr i).replace "\n" " "
    IO.println s!"{w.toHex}\t{form}\t{text}\tok\t{statusStr s'.status}\t{r.take 160}"

"""


def main():
    out, paths = sys.argv[1], sys.argv[2:]
    words = collect(paths)
    with open(out, "w") as f:
        f.write(HEADER)
        items = sorted(words.items(), key=lambda kv: kv[1][0])
        chunks = [items[i:i + 50] for i in range(0, len(items), 50)]
        for k, ch in enumerate(chunks):
            f.write(f"def part{k} : IO Unit := do\n")
            for w, (form, text) in ch:
                f.write(f'  check 0x{w}#32 "{form}" "{text}"\n')
            f.write("\n")
        for k in range(len(chunks)):
            f.write(f"#eval part{k}\n")
    print(f"{len(words)} distinct words -> {out}", file=sys.stderr)


if __name__ == "__main__":
    main()
