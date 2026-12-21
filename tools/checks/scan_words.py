#!/usr/bin/env python3
"""TRUSTED.md T-4: no trap or undecodable instruction in the code our statements cover.

Decides from the 32-bit instruction WORDS, never from mnemonic text (aarch64_words.classify):
exception-generating (svc/hvc/smc/brk/hlt/dcps/tcancel), UDF, or not decodable by the disassembler.

Usage:
  scan_words.py --objects            spike objects kernels/spike_*/*.o: every executable section, whole
  scan_words.py --lib LIBTORCH_CPU   every address of every manifest range of kernels/torch_sum/wheel/
                                     bytes.sha256, read from the library (sha256 checked first)
  scan_words.py --listing FILE...    the words of listings (used by the fixtures)
Env OBJDUMP (default aarch64-linux-gnu-objdump; the ARM runner uses its native objdump).
Exit 0 iff every scanned word is clean and every input was complete; any error fails.
"""
import glob, hashlib, os, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from aarch64_words import (Fail, ROOT, classify, exec_sections, load_segments, manifest, parse_listing,
                           read_vaddr, words_of)


def report(name, words, objdump):
    r = classify(words, objdump)
    bad = {k: v for k, v in r.items() if v}
    print(f"{name}: {len(words)} words, " + ", ".join(f"{len(v)} {k}" for k, v in r.items()))
    for k, v in bad.items():
        for i in v[:5]:
            print(f"FAIL: {name}: {k} word {words[i]:08x} at offset {4 * i:#x}")
    return not bad


def main(argv):
    objdump = os.environ.get("OBJDUMP", "aarch64-linux-gnu-objdump")
    ok, n = True, 0
    try:
        if argv[:1] == ["--objects"]:
            objs = sorted(glob.glob(str(ROOT / "kernels/spike_*/*.o")))
            if not objs:
                raise Fail("no spike objects found")
            for o in objs:
                secs = exec_sections(pathlib.Path(o).read_bytes())
                if not secs:
                    raise Fail(f"{o}: no executable section")
                for nm, blob in secs:
                    ok &= report(f"{os.path.relpath(o, ROOT)}{nm}", words_of(blob), objdump); n += 1
        elif argv[:1] == ["--lib"] and len(argv) == 2:
            data = pathlib.Path(argv[1]).read_bytes()
            man = manifest()
            h = hashlib.sha256(data).hexdigest()
            if h != man["lib"]:
                raise Fail(f"library sha256 {h}, manifest {man['lib']}")
            segs = load_segments(data)
            for name, (_, start, end) in sorted(man["listings"].items()):
                ok &= report(f"{name} [{start:#x},{end:#x})", words_of(read_vaddr(data, segs, start, end - start)), objdump); n += 1
        elif argv[:1] == ["--listing"] and len(argv) > 1:
            for f in argv[1:]:
                ok &= report(f, [w for _, w in parse_listing(f)], objdump); n += 1
        else:
            raise Fail(__doc__)
        if n == 0:
            raise Fail("nothing scanned")
    except (Fail, OSError) as e:
        print(f"FAIL: {e}"); ok = False
    print("scan_words:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


sys.exit(main(sys.argv[1:]))
