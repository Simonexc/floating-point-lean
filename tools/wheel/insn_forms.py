"""Count distinct AArch64 instruction forms in llvm-objdump listings.

Usage: python3 -I tools/wheel/insn_forms.py file.s [file.s ...]
Input: `llvm-objdump -d --no-show-raw-insn` output (raw-insn listings also work).
Output: per file, one line per form: count, form, one example.
A "form" is the mnemonic plus operand shape: register numbers, immediates and branch
targets are abstracted, but register class/arrangement, addressing mode and predication
are kept (e.g. `fadd V.4s, V.4s, V.4s`, `ldur Q, [X, #imm]`, `ld1w { Z.s }, P/z, [X, X, lsl #imm]`).
"""
import re
import sys
from collections import Counter

LINE = re.compile(r"^\s*([0-9a-f]+):\s+(?:(?:[0-9a-f]{2} ){4}|[0-9a-f]{8}\s+)?\s*(\S+)\s*(.*)$")


def shape(ops: str) -> str:
    ops = re.sub(r"\s*//.*$", "", ops)
    ops = re.sub(r"<[^>]*>", "", ops).strip()
    ops = re.sub(r"#-?(0x[0-9a-f]+|\d+(\.\d+)?)", "#imm", ops)
    ops = re.sub(r"\b0x[0-9a-f]+\b", "label", ops)
    ops = re.sub(r"\bv\d+\.(\d*[bhsd])\[\d+\]", r"V.\1[i]", ops)
    ops = re.sub(r"\bv\d+\.(\d*[bhsd])", r"V.\1", ops)
    ops = re.sub(r"\bz\d+\.([bhsdq])\[\d+\]", r"Z.\1[i]", ops)
    ops = re.sub(r"\bz\d+\.([bhsdq])", r"Z.\1", ops)
    ops = re.sub(r"\bp\d+(/[zm])?", lambda m: "P" + (m.group(1) or ""), ops)
    ops = re.sub(r"\b(xzr|wzr)\b", lambda m: m.group(1).upper(), ops)
    ops = re.sub(r"\bsp\b", "SP", ops)
    ops = re.sub(r"\bx\d+\b", "X", ops)
    ops = re.sub(r"\bw\d+\b", "W", ops)
    for c in "qdshb":
        ops = re.sub(rf"\b{c}\d+\b", c.upper(), ops)
    return ops


def forms(path):
    c, ex = Counter(), {}
    for line in open(path):
        m = LINE.match(line)
        if not m:
            continue
        mn, ops = m.group(2), m.group(3)
        if mn.startswith("<") or mn.endswith(":"):
            continue
        f = (mn + " " + shape(ops)).strip()
        c[f] += 1
        ex.setdefault(f, (m.group(1), (mn + " " + re.sub(r"\s*<.*$", "", ops)).strip()))
    return c, ex


def main():
    for p in sys.argv[1:]:
        c, ex = forms(p)
        print(f"## {p}: {sum(c.values())} instructions, {len(c)} forms")
        for f, n in sorted(c.items(), key=lambda kv: (kv[0].split()[0], kv[0])):
            print(f"{n:5d}  {f:45s}  e.g. {ex[f][0]}: {ex[f][1]}")
        print()


if __name__ == "__main__":
    main()
