#!/usr/bin/env python3
"""Torch side of the torch.sum conformance test.

Usage: run_torch_sum.py CASES [OUT]   (OUT defaults to stdout)

Reads cases `tag n h0 ... h(n-1)` (binary32 bits in hex) and writes, per case, the bits of
`torch.sum(x)` as 8 hex digits, x a contiguous 1-D float32 tensor built from the bits without any
float conversion, under torch.set_num_threads(1). Prints torch version, git version and
torch.backends.cpu.get_cpu_capability() to stderr (and to OUT.meta if OUT is given).
No numpy needed.
"""
import array
import sys

import torch


def main():
    torch.set_num_threads(1)
    src = sys.argv[1]
    out = open(sys.argv[2], "w") if len(sys.argv) > 2 else sys.stdout
    meta = "torch %s git %s capability %s threads %d byteorder %s\n" % (
        torch.__version__, torch.version.git_version,
        torch.backends.cpu.get_cpu_capability(), torch.get_num_threads(), sys.byteorder)
    sys.stderr.write(meta)
    if len(sys.argv) > 2:
        with open(sys.argv[2] + ".meta", "w") as m:
            m.write(meta)
    assert sys.byteorder == "little"
    assert array.array("I").itemsize == 4
    empty = torch.empty(0, dtype=torch.float32)
    tsum = torch.sum
    with open(src, "rb") as f:
        for lineno, line in enumerate(f, 1):
            tag_end = line.index(b" ")
            n_end = line.find(b" ", tag_end + 1)
            if n_end < 0:
                n_end = len(line.rstrip())
            n = int(line[tag_end + 1:n_end])
            if n == 0:
                x = empty
            else:
                raw = bytes.fromhex(line[n_end:].decode("ascii"))  # big-endian words
                if len(raw) != 4 * n:
                    raise SystemExit("line %d: n = %d but %d bytes" % (lineno, n, len(raw)))
                a = array.array("I", raw)
                a.byteswap()
                x = torch.frombuffer(a, dtype=torch.float32)
            assert x.is_contiguous() and x.dim() == 1 and x.numel() == n
            r = tsum(x)
            out.write("%08x\n" % (r.view(torch.int32).item() & 0xffffffff))
    out.flush()


if __name__ == "__main__":
    main()
