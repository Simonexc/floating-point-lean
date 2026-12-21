#!/usr/bin/env python3
"""Hash of everything a compiled Lean model executable depends on.

Usage: ci/model_hash.py ROOT_MODULE [EXTRA_FILE...]    (or --list ROOT_MODULE: the files hashed)

Follows `import` lines from ROOT_MODULE through our own sources (srcDirs lean/, tests/fp_cosim/,
tests/conformance/) and hashes, in a fixed order: the path and contents of every file reached, the
pinned AlphaProof Code commit (the vendor/code-verification gitlink in HEAD), lean-toolchain,
lake-manifest.json (pins Mathlib), lakefile.toml (executable roots), tests/fp_cosim/params.sh (corpus
sizes) and any EXTRA_FILE (e.g. progs.txt, read by the model at run time).
Imports not found in our srcDirs resolve to those pinned packages. Prints the sha256 hex digest.
Committed model expectations (tests/fp_cosim/digests.txt, prog_digests.txt,
tests/conformance/model_digests.txt) record this hash; CI recomputes it and fails if it differs, so
the expectations cannot go stale when the model changes (ci/check_model_binding.sh).
"""
import hashlib
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_DIRS = ["lean", "tests/fp_cosim", "tests/conformance"]
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(.+)$")


def find(mod):
    rel = mod.replace(".", "/") + ".lean"
    for d in SRC_DIRS:
        p = os.path.join(d, rel)
        if os.path.isfile(os.path.join(ROOT, p)):
            return p
    return None


def imports(path):
    """Every `import` (also `public import`, `meta import`) anywhere in the file. Lean only allows
    imports in the header, so scanning the whole file never misses one; a stray match in a comment
    only adds a file to the hash (conservative)."""
    out = []
    with open(os.path.join(ROOT, path)) as f:
        for line in f:
            m = IMPORT.match(line)
            if m:
                out += [w for w in m.group(1).split("--", 1)[0].split() if w not in ("all",)]
    return out


def closure(root_mod):
    seen, todo = set(), [root_mod]
    files = set()
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        p = find(m)
        if p is None:
            continue
        files.add(p)
        todo += imports(p)
    if not files:
        sys.exit("model_hash: root module %s not found" % root_mod)
    return sorted(files)


def main():
    if sys.argv[1] == "--list":
        print("\n".join(closure(sys.argv[2])))
        return
    root_mod, extras = sys.argv[1], sys.argv[2:]
    h = hashlib.sha256()
    for p in closure(root_mod):
        h.update(("file %s\n" % p).encode())
        h.update(open(os.path.join(ROOT, p), "rb").read())
    vendor = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD:vendor/code-verification"],
                            capture_output=True, text=True, check=True).stdout.strip()
    h.update(("vendor %s\n" % vendor).encode())
    for p in ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "tests/fp_cosim/params.sh"] + extras:
        h.update(("file %s\n" % p).encode())
        h.update(open(os.path.join(ROOT, p), "rb").read())
    print(h.hexdigest())


if __name__ == "__main__":
    main()
