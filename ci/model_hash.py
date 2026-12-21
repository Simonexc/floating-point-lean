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


def strip_comments(text, path):
    """The text with `--` line comments and nested `/- -/` block comments (doc comments included)
    replaced by spaces (newlines kept). Raises on an unterminated block comment."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2; out.append("  "); continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; out.append("  "); continue
        if depth:
            out.append("\n" if text[i] == "\n" else " "); i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i); j = len(text) if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        out.append(text[i]); i += 1
    if depth:
        raise SystemExit("model_hash: unterminated block comment in %s" % path)
    return "".join(out)


TOKEN = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_.'!?]*|\S)")


def imports(path):
    """The modules imported by the file's header, parsed by Lean's header grammar
    (`module`? `prelude`? (`public`|`private`)? `meta`? `import` `all`? IDENT …), with any whitespace,
    newlines included, between tokens (round 4: `import\nLean` is an import of `Lean`). After an
    imported name, further plain identifiers that are not command keywords are also taken as module
    names (a superset: a word that is no module of ours resolves to nothing). The header ends at the
    first command keyword or ASCII punctuation. Fails (round 4, N4) on `«` or any non-ASCII character
    in the header, since such a name could not be resolved reliably, and on an `import` with no name."""
    text = strip_comments(open(os.path.join(ROOT, path), encoding="utf-8").read(), path)
    out, pos, want_name = [], 0, False
    while True:
        m = TOKEN.match(text, pos)
        if not m:
            break
        tok, pos = m.group(1), m.end()
        if not tok.isascii() or tok == "\u00ab":
            raise SystemExit("model_hash: non-ASCII or guillemet token %r in the import header of %s" % (tok, path))
        ident = re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.'!?]*", tok) is not None
        if want_name:
            if not ident or tok in COMMANDS or tok in HEADER_WORDS - {"all"}:
                raise SystemExit("model_hash: `import` without a module name in %s" % path)
            if tok == "all":
                continue
            out.append(tok); want_name = False
            continue
        if tok == "import":
            want_name = True
        elif tok in HEADER_WORDS:
            continue
        elif ident and tok not in COMMANDS and out:
            out.append(tok)        # superset: another name after an import
        else:
            break
    if want_name:
        raise SystemExit("model_hash: `import` without a module name in %s" % path)
    return out


HEADER_WORDS = {"module", "prelude", "import", "public", "private", "meta", "all"}
COMMANDS = {"def", "theorem", "lemma", "abbrev", "instance", "structure", "class", "inductive",
            "namespace", "section", "end", "open", "export", "set_option", "noncomputable", "universe",
            "variable", "attribute", "example", "axiom", "opaque", "protected", "partial", "unsafe",
            "mutual", "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "infix",
            "infixl", "infixr", "prefix", "postfix", "initialize", "builtin_initialize", "deriving",
            "run_cmd", "run_elab", "run_meta", "local", "scoped", "omit", "include", "declare_syntax_cat"}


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
