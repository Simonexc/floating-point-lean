#!/usr/bin/env python3
"""Generate 'n x0 .. x{n-1}' lines (hex binary32) for the vsum spike: the sum-spike distribution
plus NaN-heavy arrays (distinct payloads, both signs, quiet and signalling) that exercise the operand
order of every addition. Usage: gen_vsum_cases.py COUNT SEED"""
import random, struct, sys
EDGE = [0x00000000, 0x80000000, 0x00000001, 0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff,
        0x7f800000, 0xff800000, 0x7fc00000, 0x7fc12345, 0x7f812345, 0x3f800000, 0xbf800000, 0x33800000]
def f2b(x): return struct.unpack('<I', struct.pack('<f', x))[0]
def nan(rng):
    payload = rng.getrandbits(22) | (0 if rng.random() < 0.5 else 1)
    quiet = 0x400000 if rng.random() < 0.7 else 0
    return (rng.getrandbits(1) << 31) | 0x7f800000 | quiet | payload
def main():
    count, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    print(0)
    for _ in range(count):
        n = rng.choice([1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 31, 33, rng.randrange(0, 200)])
        k = rng.random()
        xs = []
        for _ in range(n):
            if k < 0.25:   xs.append(rng.getrandbits(32))
            elif k < 0.65: xs.append(f2b(rng.uniform(-1e3, 1e3)))
            elif k < 0.75: xs.append(f2b(rng.uniform(0, 1)) if rng.random() < 0.9 else rng.choice(EDGE))
            elif k < 0.85: xs.append(rng.choice(EDGE + [f2b(rng.uniform(-1, 1))]))
            else:          xs.append(nan(rng) if rng.random() < 0.6 else f2b(rng.uniform(-10, 10)))
        print(n, *(f"{x:08x}" for x in xs))
if __name__ == "__main__":
    main()
