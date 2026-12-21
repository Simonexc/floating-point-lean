#!/usr/bin/env python3
"""Compare torch.sum results with the schedule model's results.

Usage: compare_sum.py CASES MODEL_OUT TORCH_OUT [--max-show K]

Result files hold one 8-hex-digit line per case (gzip accepted, by .gz suffix). The three files are
read in lock step with itertools.zip_longest, so a file that ends early (or late) is a failure, never
silently truncated. Every mismatching case is put in exactly one class:

  non-nan        at least one side is not a NaN (a numerical difference: always serious)
  nan-sign       both NaN, differ only in the sign bit
  nan-quiet      both NaN, differ in the quiet bit (bit 22), and possibly also in sign
  nan-payload    both NaN, same quiet bit, differ in the low 22 payload bits (and possibly sign)

Prints the totals, the class counts per case tag and the first K mismatching cases. A line that is not
exactly 8 hex digits counts as a malformed-line failure. Exit status 1 on any mismatch, malformed line
or length difference, 0 otherwise.
"""
import argparse
import collections
import gzip
import itertools
import re
import sys

HEX8 = re.compile(r"^[0-9a-fA-F]{8}$")
CLASSES = ("non-nan", "nan-sign", "nan-quiet", "nan-payload")


def opener(p):
    return gzip.open(p, "rt") if p.endswith(".gz") else open(p)


def is_nan(b):
    return (b & 0x7f800000) == 0x7f800000 and (b & 0x7fffff) != 0


def classify(mb, tb):
    if not (is_nan(mb) and is_nan(tb)):
        return "non-nan"
    d = mb ^ tb
    if d == 0x80000000:
        return "nan-sign"
    if d & 0x00400000:
        return "nan-quiet"
    return "nan-payload"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases")
    ap.add_argument("model")
    ap.add_argument("torch")
    ap.add_argument("--max-show", type=int, default=20)
    a = ap.parse_args()
    per_tag = collections.Counter()
    cls_tag = collections.defaultdict(collections.Counter)
    cls_all = collections.Counter()
    shown = total = bad = malformed = 0
    length_problem = None
    with opener(a.cases) as fc, opener(a.model) as fm, opener(a.torch) as ft:
        for lineno, (c, m, t) in enumerate(itertools.zip_longest(fc, fm, ft), 1):
            if c is None or m is None or t is None:
                length_problem = (lineno, [x is not None for x in (c, m, t)])
                break
            tag, n = c.split(" ", 2)[:2]
            n = int(n.strip())
            total += 1
            per_tag[tag] += 1
            m, t = m.strip(), t.strip()
            if not (HEX8.match(m) and HEX8.match(t)):
                malformed += 1
                print("MALFORMED line %d model %r torch %r" % (lineno, m, t))
                continue
            mb, tb = int(m, 16), int(t, 16)
            if mb != tb:
                bad += 1
                k = classify(mb, tb)
                cls_tag[tag][k] += 1
                cls_all[k] += 1
                if shown < a.max_show:
                    shown += 1
                    head = " ".join(c.split()[2:2 + 12])
                    print("MISMATCH line %d tag %s n %d model %08x torch %08x class %s  x[:12] = %s"
                          % (lineno, tag, n, mb, tb, k, head))
    if length_problem:
        print("LENGTH DIFFERENCE at line %d: present cases/model/torch = %s"
              % length_problem)
    print("cases %d mismatches %d malformed %d length-ok %s" % (total, bad, malformed, length_problem is None))
    print("  classes: " + ", ".join("%s %d" % (k, cls_all[k]) for k in CLASSES))
    for tag in sorted(per_tag):
        if cls_tag[tag]:
            print("  %-14s %8d cases %8d mismatches (%s)"
                  % (tag, per_tag[tag], sum(cls_tag[tag].values()),
                     ", ".join("%s %d" % (k, cls_tag[tag][k]) for k in CLASSES if cls_tag[tag][k])))
    sys.exit(1 if (bad or malformed or length_problem) else 0)


if __name__ == "__main__":
    main()
