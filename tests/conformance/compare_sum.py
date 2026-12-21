#!/usr/bin/env python3
"""Compare torch.sum results with the schedule model's results.

Usage: compare_sum.py CASES MODEL_OUT TORCH_OUT [--max-show K]

Result files hold one 8-hex-digit line per case (gzip accepted, by .gz suffix). Prints the totals,
mismatches per case tag, mismatches where both results are NaN (payload only) separately, and the
first K mismatching cases (tag, n, line number). Exit status 1 on any mismatch or length difference.
"""
import argparse
import collections
import gzip
import sys


def opener(p):
    return gzip.open(p, "rt") if p.endswith(".gz") else open(p)


def is_nan(b):
    return (b & 0x7f800000) == 0x7f800000 and (b & 0x7fffff) != 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases")
    ap.add_argument("model")
    ap.add_argument("torch")
    ap.add_argument("--max-show", type=int, default=20)
    a = ap.parse_args()
    per_tag = collections.Counter()
    bad_tag = collections.Counter()
    nan_only = collections.Counter()
    shown = 0
    total = bad = 0
    with opener(a.cases) as fc, opener(a.model) as fm, opener(a.torch) as ft:
        for lineno, (c, m, t) in enumerate(zip(fc, fm, ft), 1):
            tag, n = c.split(" ", 2)[:2]
            n = int(n.strip())
            total += 1
            per_tag[tag] += 1
            mb, tb = int(m, 16), int(t, 16)
            if mb != tb:
                bad += 1
                bad_tag[tag] += 1
                if is_nan(mb) and is_nan(tb):
                    nan_only[tag] += 1
                if shown < a.max_show:
                    shown += 1
                    head = " ".join(c.split()[2:2 + 12])
                    print("MISMATCH line %d tag %s n %d model %08x torch %08x  x[:12] = %s"
                          % (lineno, tag, n, mb, tb, head))
        rest = [f.readline() for f in (fc, fm, ft)]
    if any(rest):
        print("LENGTH DIFFERENCE after %d cases: leftover cases/model/torch = %s"
              % (total, [bool(x) for x in rest]))
        bad += 1
    print("cases %d mismatches %d (NaN-payload-only %d)" % (total, bad, sum(nan_only.values())))
    for tag in sorted(per_tag):
        if bad_tag[tag]:
            print("  %-14s %8d cases %8d mismatches (%d NaN-payload-only)"
                  % (tag, per_tag[tag], bad_tag[tag], nan_only[tag]))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
