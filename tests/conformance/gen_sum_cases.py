#!/usr/bin/env python3
"""Deterministic case generator for the torch.sum conformance test (schedule model L1).

Usage: gen_sum_cases.py [--seed S] [--scale F] [--no-huge] > cases.txt

Writes one case per line: `tag n h0 h1 ... h(n-1)`, each h a binary32 bit pattern as 8 lower-case hex
digits. Pure Python, own PRNG (splitmix64): the output is byte-identical on every platform and Python 3
version for the same arguments. `--scale` multiplies the per-section case counts (default 1.0 gives
about 1.05 million cases); `--no-huge` drops the two 16.8M-element cases where level_power becomes 5.

Sections (see reports/phase0/l1_model.md):
  A  every n in 0..200, 2500 cases each, cycling over the value kinds
  B  every n in 0..64, 8000 more cases each (scalar path n < 4, tails n < 32)
  C  random n in 201..1200 (20000 cases) and octave-uniform n in 1024..32767 (2000 cases)
  D  n = T + d around cascade thresholds T (rows of 32 floats: 16, 32, 256, 512, 4096, 2*4096,
     3*4096 rows), d in a fixed offset set
  E  level_power change: n = 2^24 + 31 (m = 2^19 rows: level_power 4, 128 level-3 promotions) and
     n = 2^24 + 32 (m = 2^19 + 1: level_power 5)
  F  fixed hand-written cases (Astra's reordering example, signed zeros, NaN payloads)
"""
import argparse
import sys

MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed):
        self.s = seed & MASK64

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def below(self, k):
        """Uniform in [0, k) (k small; modulo bias is irrelevant here)."""
        return self.next() % k


SPECIALS = [
    0x00000000, 0x80000000,              # +-0
    0x00000001, 0x80000001,              # +-min subnormal
    0x007fffff, 0x807fffff,              # +-max subnormal
    0x00400000, 0x80400000,              # subnormal
    0x00800000, 0x80800000,              # +-min normal
    0x7f7fffff, 0xff7fffff,              # +-max finite
    0x7f000000, 0xff000000,              # 2^127
    0x7f800000, 0xff800000,              # +-inf
    0x7fc00000, 0xffc00000,              # default qNaN, negative
    0x7fc12345, 0xffd00001, 0x7fffffff,  # qNaN payloads
    0x7f800001, 0xff812345, 0x7fbfffff,  # sNaN payloads
    0x3f800000, 0xbf800000,              # +-1
    0x4b800000, 0xcb800000,              # +-2^24
    0x33800000, 0xb3800000,              # +-2^-24
    0x4b000001, 0x3f800001,              # odd significands
]
NANS = [0x7fc00000, 0xffc00000, 0x7fc12345, 0xffd00001, 0x7fffffff,
        0x7f800001, 0xff812345, 0x7fbfffff, 0x7fa00000]
INFS = [0x7f800000, 0xff800000]


def f_wide(r):
    z = r.next()
    return ((z & 1) << 31) | ((103 + (z >> 1) % 49) << 23) | ((z >> 8) & 0x7fffff)


def f_norm(r):
    z = r.next()
    return ((z & 1) << 31) | ((120 + (z >> 1) % 15) << 23) | ((z >> 8) & 0x7fffff)


def f_full(r):
    z = r.next()
    return ((z & 1) << 31) | (((z >> 1) % 255) << 23) | ((z >> 8) & 0x7fffff)


def f_raw(r):
    return r.next() & 0xffffffff


def f_spec(r):
    return SPECIALS[r.below(len(SPECIALS))]


def f_sub(r):
    z = r.next()
    e = 0 if (z >> 1) % 4 else 1 + (z >> 3) % 2
    return ((z & 1) << 31) | (e << 23) | ((z >> 8) & 0x7fffff)


def f_ovf(r):
    z = r.next()
    return ((z & 1) << 31) | ((250 + (z >> 1) % 5) << 23) | ((z >> 8) & 0x7fffff)


def f_int(r):
    v = r.below(17) - 8
    if v == 0:
        return 0x80000000 if r.below(2) else 0
    return float_bits_of_small_int(v)


def float_bits_of_small_int(v):
    s = 0x80000000 if v < 0 else 0
    a = abs(v)
    if a == 0:
        return s
    e = a.bit_length() - 1
    return s | ((127 + e) << 23) | ((a - (1 << e)) << (23 - e))


def f_zero(r):
    return 0x80000000 if r.below(2) else 0


def gen_mix(r, n):
    out = []
    for _ in range(n):
        c = r.below(20)
        if c < 12:
            out.append(f_wide(r))
        elif c < 15:
            out.append(f_spec(r))
        elif c < 18 and out:
            out.append(out[r.below(len(out))] ^ 0x80000000)  # cancel an earlier element
        else:
            out.append(f_full(r))
    return out


def gen_canc(r, n):
    out = []
    for _ in range(n):
        c = r.below(10)
        if c < 3:
            out.append(((r.below(2)) << 31) | ((127 + 20 + r.below(11)) << 23))  # +-2^20..2^30
        elif c < 7:
            out.append(float_bits_of_small_int(r.below(4)) if r.below(8) else 0x80000000)
        elif out:
            out.append(out[r.below(len(out))] ^ 0x80000000)
        else:
            out.append(0x3f800000)
    return out


def gen_rare(r, n, pool):
    """Wide values with one or two elements from `pool` (NaNs or infinities) at random positions."""
    out = [f_wide(r) for _ in range(n)]
    for _ in range(1 + r.below(2) if n else 0):
        out[r.below(n)] = pool[r.below(len(pool))]
    return out


def gen_onehot(r, n):
    """All +-0 except one element: tests which position each input lands in for signed zeros."""
    out = [f_zero(r) for _ in range(n)]
    if n:
        out[r.below(n)] = f_wide(r)
    return out


SIMPLE = {
    "wide": f_wide, "norm": f_norm, "full": f_full, "raw": f_raw, "spec": f_spec,
    "sub": f_sub, "ovf": f_ovf, "int": f_int, "zero": f_zero,
}
KINDS = ["wide", "wide", "wide", "norm", "full", "mix", "mix", "canc", "spec", "raw",
         "sub", "ovf", "int", "zero", "nan", "inf", "onehot"]


def gen(kind, r, n):
    f = SIMPLE.get(kind)
    if f is not None:
        return [f(r) for _ in range(n)]
    if kind == "mix":
        return gen_mix(r, n)
    if kind == "canc":
        return gen_canc(r, n)
    if kind == "nan":
        return gen_rare(r, n, NANS)
    if kind == "inf":
        return gen_rare(r, n, INFS)
    if kind == "onehot":
        return gen_onehot(r, n)
    raise ValueError(kind)


def emit(w, tag, xs):
    w(tag + " " + str(len(xs)) + ("".join(" %08x" % x for x in xs)) + "\n")


def thresholds():
    """Cascade thresholds in elements, for rows of 32 floats (NEON: ilp 8 x 4 lanes; AVX2/SVE256:
    4 x 8; level_power = 4: blocks of 16 rows, level-2 promotion every 256 rows, level-3 every 4096
    rows)."""
    ts = set()
    for rows in (16, 32, 256, 512, 4096, 2 * 4096, 3 * 4096):
        ts.add(32 * rows)
    return sorted(ts)


OFFSETS = [-65, -64, -63, -33, -32, -31, -17, -16, -15] + list(range(-8, 9)) + \
    [15, 16, 17, 31, 32, 33, 63, 64, 65]
OFFSETS_LARGE = [-33, -32, -31, -1, 0, 1, 31, 32, 33]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20261221)
    ap.add_argument("--scale", type=float, default=1.0)
    ap.add_argument("--no-huge", action="store_true")
    ap.add_argument("--lp5-only", action="store_true",
                    help="emit only set G: 16 cases just above the level_power 4 -> 5 change (n >= 2^24 + 32)")
    a = ap.parse_args()
    out = sys.stdout
    w = out.write
    root = SplitMix64(a.seed)
    if a.lp5_only:
        # G: level_power = 5 (m = n/32 >= 2^19 + 1), various m and tails, value kinds incl. specials.
        r = SplitMix64(root.next())
        base = 1 << 24
        ns = [base + 32, base + 33, base + 63, base + 32 * 2 + 5, base + 32 * 31 + 7, base + 32 * 32,
              base + 32 * 1000 + 17, base + 32 * 4096 + 3, base + 32 * 32768 + 31, base + 32 * 65536,
              base + 32 * 123457 + 9, 2 * base - 1, 2 * base, 2 * base + 32 * 77 + 11,
              base + 32 * 5 + 1, base + 32 * 3 + 30]
        kinds = ["wide", "mix", "spec", "canc"]
        for i, n in enumerate(ns):
            kind = kinds[i % len(kinds)]
            emit(w, "G." + kind, gen(kind, r, n))
        return

    def sub_rng():
        return SplitMix64(root.next())

    def cnt(k):
        return max(1, int(k * a.scale))

    # A: dense small lengths
    for n in range(0, 201):
        r = sub_rng()
        for c in range(cnt(2500)):
            kind = KINDS[c % len(KINDS)]
            emit(w, "A." + kind, gen(kind, r, n))
    # B: very small lengths, more cases
    for n in range(0, 65):
        r = sub_rng()
        for c in range(cnt(8000)):
            kind = KINDS[(c + 7) % len(KINDS)]
            emit(w, "B." + kind, gen(kind, r, n))
    # C: medium lengths
    r = sub_rng()
    for c in range(cnt(20000)):
        n = 201 + r.below(1000)
        kind = KINDS[c % len(KINDS)]
        emit(w, "C." + kind, gen(kind, r, n))
    for c in range(cnt(2000)):
        # roughly log-uniform in [1024, 32767], integers only: pick an octave, then uniform in it
        k = 10 + r.below(5)  # octave [2^k, 2^(k+1)), k = 10..14
        n = (1 << k) + r.below(1 << k)
        kind = KINDS[c % len(KINDS)]
        emit(w, "C." + kind, gen(kind, r, n))
    # D: cascade thresholds
    r = sub_rng()
    for t in thresholds():
        if t < 50000:
            for d in OFFSETS:
                for kind in ("wide", "mix"):
                    emit(w, "D." + kind, gen(kind, r, t + d))
        else:
            for i, d in enumerate(OFFSETS_LARGE):
                kind = ("wide", "mix")[i % 2]
                emit(w, "D." + kind, gen(kind, r, t + d))
    # E: level_power change
    if not a.no_huge:
        r = sub_rng()
        for n in ((1 << 24) + 31, (1 << 24) + 32):
            emit(w, "E.wide", gen("wide", r, n))
    # F: fixed cases
    emit(w, "F.astra", [0x4b800000, 0x3f800000, 0, 0, 0xcb800000, 0, 0, 0])
    for n in range(1, 70):
        emit(w, "F.negzero", [0x80000000] * n)
        emit(w, "F.ones", [0x3f800000] * n)
        emit(w, "F.nanfirst", [0x7fc00001] + [0x7fc00002] * (n - 1))
        emit(w, "F.nanorder", [0x7fc00000 + i + 1 for i in range(n)])
        emit(w, "F.snanorder", [0x7f800000 + i + 1 for i in range(n)])
        emit(w, "F.infnan", [0x7f800000 if i % 2 else 0xff800000 for i in range(n)])
        emit(w, "F.position", [0x4b800000 if i == n - 1 else 0x3f800000 for i in range(n)])


if __name__ == "__main__":
    main()
