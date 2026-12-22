#!/usr/bin/env python3
"""Pinned bytes in Lean -> wheel manifest link (TRUSTED.md T-11).

Checks, failing closed on any error, that the byte literal `pinnedCode` in
lean/FPLean/Kernels/TorchSum/Proofs/SVE128/PinnedCode.lean
  1. is the file's only definition and is one plain list of `0x??#8` literals;
  2. has the length and the sha256 recorded for vis_float_SVE128.raw.s in
     kernels/torch_sum/wheel/bytes.sha256 (the ARM job checks that manifest against the library of
     the installed wheel: tools/checks/wheel_bytes.py);
  3. equals the words of that listing, byte by byte.

Usage: pinned_code.py [LEAN_FILE]      (LEAN_FILE: another file, for the negative fixtures)
"""
import hashlib, pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from aarch64_words import Fail, WHEEL, manifest, parse_listing

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean/FPLean/Kernels/TorchSum/Proofs/SVE128/PinnedCode.lean"
LISTING = "vis_float_SVE128.raw.s"


def literal(path):
    src = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    m = re.fullmatch(r"\s*import Init\.Data\.BitVec\s+set_option autoImplicit false\s+set_option maxRecDepth 100000\s+"
                     r"namespace FPLean\.Kernels\.SVE128\s+def pinnedCode : List \(BitVec 8\) :=\s*"
                     r"\[([^\[\]]*)\]\s*end FPLean\.Kernels\.SVE128\s*", src)
    if not m:
        raise Fail(f"{path}: not of the expected form (one definition, one byte list)")
    items = [x.strip() for x in m[1].split(",")]
    for x in items:
        if not re.fullmatch(r"0x[0-9a-f]{2}#8", x):
            raise Fail(f"{path}: not a byte literal: {x!r}")
    return bytes(int(x[2:4], 16) for x in items)


def main(argv):
    try:
        got = literal(pathlib.Path(argv[0]) if argv else LEAN)
        sha, start, end = manifest()["listings"][LISTING]
        if len(got) != end - start:
            raise Fail(f"pinnedCode has {len(got)} bytes, manifest range {end - start}")
        words = parse_listing(WHEEL / LISTING)
        want = b"".join(w.to_bytes(4, "little") for _, w in words)
        for i, (g, w) in enumerate(zip(got, want)):
            if g != w:
                raise Fail(f"pinnedCode byte {i:#x} (address {start + i:#x}) is {g:02x}, listing {w:02x}")
        if words[0][0] != start or len(want) != end - start:
            raise Fail("listing does not cover the manifest range")
        h = hashlib.sha256(got).hexdigest()
        if h != sha:
            raise Fail(f"pinnedCode sha256 {h}, manifest {sha}")
    except (Fail, OSError, KeyError, ValueError) as e:
        print(f"pinned code: FAIL: {e}"); return 1
    print(f"pinned code: ok ({len(got)} bytes, sha256 {h}, as {LISTING} in the manifest)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
