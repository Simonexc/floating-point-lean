#!/usr/bin/env python3
"""Generate 'n x0 .. x{n-1}' lines (hex binary32) for the sum spike. Usage: gen_sum_cases.py COUNT SEED"""
import random, struct, sys
EDGE = [0x00000000, 0x80000000, 0x00000001, 0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff,
        0x7f800000, 0xff800000, 0x7fc00000, 0x7fc12345, 0x7f812345, 0x3f800000, 0xbf800000, 0x33800000]
def f2b(x): return struct.unpack('<I', struct.pack('<f', x))[0]
def main():
    count, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    print(0)
    for _ in range(count):
        n = rng.choice([1, 2, 3, 4, 5, 7, 8, 9, 16, 31, 33, rng.randrange(0, 200)])
        k = rng.random()
        xs = []
        for _ in range(n):
            if k < 0.3:   xs.append(rng.getrandbits(32))
            elif k < 0.8: xs.append(f2b(rng.uniform(-1e3, 1e3)))
            elif k < 0.9: xs.append(f2b(rng.uniform(0, 1)) if rng.random() < 0.9 else rng.choice(EDGE))
            else:         xs.append(rng.choice(EDGE + [f2b(rng.uniform(-1, 1))]))
        print(n, *(f"{x:08x}" for x in xs))
if __name__ == "__main__":
    main()
