#!/usr/bin/env python3
"""Axiom-declaration lint (ci/lint.sh): fails on any `axiom` keyword followed by a name, on the same
or a following line, with any (also Unicode or «guillemet») name, after removing comments (`--`, nested
`/- -/`, doc comments) and string literals. Usage: lint_axioms.py PATH... (files or directories)."""
import pathlib, re, sys

KW = re.compile(r"(?<![\w.'!?])axiom\s+(?=[^\s:({\[])", re.UNICODE)


def code_only(text, path):
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth:
            if text.startswith("-/", i):
                depth -= 1; i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i] == '"' and not (i and text[i - 1] == "'" and i + 1 < n and text[i + 1] == "'"):
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(" " + "\n" * text[i:j + 1].count("\n")); i = j + 1; continue
        out.append(text[i]); i += 1
    if depth:
        raise SystemExit(f"lint: unterminated block comment in {path}")
    return "".join(out)


def main(paths):
    files = []
    for p in map(pathlib.Path, paths):
        files += sorted(p.rglob("*.lean")) if p.is_dir() else [p] if p.suffix == ".lean" else []
    hits = []
    for f in files:
        code = code_only(f.read_text(), f)
        for m in KW.finditer(code):
            line = code.count("\n", 0, m.start()) + 1
            hits.append(f"{f}:{line}: {code[m.start():m.start() + 60].split(chr(10))[0]}")
    for h in hits:
        print(h)
    return 1 if hits else 0


sys.exit(main(sys.argv[1:]))
