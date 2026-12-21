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


def find(mod):
    rel = mod.replace(".", "/") + ".lean"
    for d in SRC_DIRS:
        p = os.path.join(d, rel)
        if os.path.isfile(os.path.join(ROOT, p)):
            return p
    return None


def imports(path):
    """Every imported module name, computed conservatively as a superset: the import section is
    everything from the start of the file up to the first line that begins a declaration or command
    other than `module`, `prelude`, `import`, `public`/`private`/`meta` import prefixes, comments or blank
    lines; every identifier-like word in it (after removing comments, both `--` and nested `/- -/`) is
    treated as a module name. Multiline imports (`import A\n  B`) are covered; a word that is not a
    module of ours (e.g. `import`, `all`) only resolves to nothing. Imports after the header are a Lean
    error, so stopping there misses none. Raises on an unterminated block comment."""
    text = open(os.path.join(ROOT, path)).read()
    out, i, depth, buf = [], 0, 0, []
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; buf.append(" "); continue
        if depth:
            i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i); i = len(text) if j < 0 else j; continue
        buf.append(text[i]); i += 1
    if depth:
        raise SystemExit("model_hash: unterminated block comment in %s" % path)
    header = []
    for line in "".join(buf).split("\n"):
        w = line.split()
        if w and not (line[0].isspace() or w[0] in HEADER_WORDS):
            break
        header.append(line)
    return [t for t in re.findall(r"[A-Za-z_][A-Za-z0-9_.'!?]*", "\n".join(header)) if t not in HEADER_WORDS]


HEADER_WORDS = {"module", "prelude", "import", "public", "private", "meta", "all"}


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
