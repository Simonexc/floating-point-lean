#!/usr/bin/env python3
"""Pinned bytes in Lean -> wheel manifest link (TRUSTED.md T-11).

Checks, failing closed on any error, that lean/FPLean/Kernels/TorchSum/Proofs/SVE128/PinnedCode.lean
  1. from `def pinnedCode` on is one plain list of `0x??#8` literals, with no comment token
     (`--`, `/-`, `-/`): this script never strips comments, because Lean's nest and a regex's do not;
  2. has the length and the sha256 recorded for vis_float_SVE128.raw.s in
     kernels/torch_sum/wheel/bytes.sha256 (the ARM job checks that manifest against the library of
     the installed wheel: tools/checks/wheel_bytes.py);
  3. equals the words of that listing, byte by byte;
  4. is, as a whole file, character for character the canonical rendering of that listing (`render`).
4 implies the others; they come first for their diagnostics. Independently, `PinnedListing.lean` compares
the list as Lean evaluates it with the listing (`#guard`).

Usage: pinned_code.py [LEAN_FILE]      (LEAN_FILE: another file, for the negative fixtures)
"""
import hashlib, pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from aarch64_words import Fail, WHEEL, manifest, parse_listing

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean/FPLean/Kernels/TorchSum/Proofs/SVE128/PinnedCode.lean"
LISTING = "vis_float_SVE128.raw.s"


HEADER = """-- STATUS: EVIDENCE (not an approved statement)
import Init.Data.BitVec

/-!
# The pinned machine code (item 4 of `tasks/PHASE2_FLAGSHIP.md`)

`pinnedCode`: the `0x5c4` bytes of `vectorized_inner_sum<float>` (SVE128) at `0x33dc3b0` of the pinned
wheel's `libtorch_cpu.so`, in address order. `tools/checks/pinned_code.py` (CI) checks that this literal
has the sha256 recorded in `kernels/torch_sum/wheel/bytes.sha256`, which the ARM job checks against the
installed wheel (`tools/checks/wheel_bytes.py`, TRUSTED.md T-11).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Kernels.SVE128

/-- The function's bytes, `0x33dc3b0 … 0x33dc973`. -/
"""


def render(code):
    """The only accepted text of PinnedCode.lean for these bytes: 12 literals per line."""
    x = [f"0x{b:02x}#8" for b in code]
    rows = ",\n    ".join(", ".join(x[i:i + 12]) for i in range(0, len(x), 12))
    return f"{HEADER}def pinnedCode : List (BitVec 8) :=\n  [{rows}]\n\nend FPLean.Kernels.SVE128\n"


def literal(path):
    _, sep, src = path.read_text().partition("def pinnedCode")
    if re.search(r"--|/-|-/", src):
        raise Fail(f"{path}: comment token after `def pinnedCode`")
    m = re.fullmatch(r" : List \(BitVec 8\) :=\s*\[([^\[\]]*)\]\s*end FPLean\.Kernels\.SVE128\s*", src)
    if not m:
        raise Fail(f"{path}: not of the expected form (one definition, one byte list)")
    items = [x.strip() for x in m[1].split(",")]
    for x in items:
        if not re.fullmatch(r"0x[0-9a-f]{2}#8", x):
            raise Fail(f"{path}: not a byte literal: {x!r}")
    return bytes(int(x[2:4], 16) for x in items)


def main(argv):
    try:
        path = pathlib.Path(argv[0]) if argv else LEAN
        got = literal(path)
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
        if path.read_bytes() != render(want).encode():
            raise Fail(f"{path}: not the canonical rendering of the listing")
    except (Fail, OSError, KeyError, ValueError) as e:
        print(f"pinned code: FAIL: {e}"); return 1
    print(f"pinned code: ok ({len(got)} bytes, sha256 {h}, as {LISTING} in the manifest)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
