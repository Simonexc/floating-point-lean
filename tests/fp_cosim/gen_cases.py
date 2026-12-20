#!/usr/bin/env python3
"""Generate binary32 operand pairs for FADD cosim: directed edge cases x edge cases, then seeded random.
Usage: gen_cases.py N_RANDOM SEED > cases.txt   (one 'aaaaaaaa bbbbbbbb' hex pair per line)"""
import random, sys

EDGE = [
    0x00000000, 0x80000000,              # +0, -0
    0x00000001, 0x80000001,              # min subnormal
    0x007fffff, 0x807fffff,              # max subnormal
    0x00800000, 0x80800000,              # min normal
    0x7f7fffff, 0xff7fffff,              # max finite
    0x7f800000, 0xff800000,              # +inf, -inf
    0x7fc00000, 0xffc00000,              # default qNaN, negative qNaN
    0x7fc12345, 0x7f812345, 0xff800001,  # qNaN payload, sNaN payloads
    0x3f800000, 0xbf800000,              # +1, -1
    0x33800000, 0x33800001, 0xb3800000,  # 2^-24 and neighbours: ties at 1.0
    0x34000000, 0x3f800001, 0x4b800000,  # 2^-23, 1+ulp, 2^24
    0x00400000, 0x80400000,              # mid subnormal
]

def main():
    n, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    for a in EDGE:
        for b in EDGE:
            print(f"{a:08x} {b:08x}")
    for _ in range(n):
        kind = rng.random()
        if kind < 0.5:   # uniform bit patterns
            a, b = rng.getrandbits(32), rng.getrandbits(32)
        else:            # close exponents: cancellation and rounding-heavy cases
            a = rng.getrandbits(32)
            b = (a & 0xff800000) ^ (rng.getrandbits(1) << 31) | rng.getrandbits(23)
        print(f"{a:08x} {b:08x}")

if __name__ == "__main__":
    main()
