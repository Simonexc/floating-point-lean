#!/usr/bin/env python3
"""Wheel -> bytes link (TRUSTED.md T-11).

Checks, failing closed on any error, that
  1. the given libtorch_cpu.so has the sha256 recorded in the manifest kernels/torch_sum/wheel/bytes.sha256;
  2. the listings kernels/torch_sum/wheel/*.raw.s are EXACTLY the manifest's set (a missing or an extra
     listing fails);
  3. each listing is complete and well-formed (aarch64_words.parse_listing), covers exactly the
     manifest's address range [start, end), and every listed word equals the library's 4 bytes at that
     address;
  4. the sha256 of each range's bytes equals the manifest's.

Usage: wheel_bytes.py LIBTORCH_CPU_SO                 check (the CI gate)
       wheel_bytes.py LIBTORCH_CPU_SO --listing F     check one listing (negative controls / fixtures)
       wheel_bytes.py LIBTORCH_CPU_SO --update        rewrite the manifest from the current listings
"""
import hashlib, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from aarch64_words import Fail, MANIFEST, WHEEL, load_segments, manifest, parse_listing, read_vaddr, words_of


def check_listing(path, data, segs, rng):
    words = parse_listing(path)
    start, end = words[0][0], words[-1][0] + 4
    if rng is not None and (start, end) != rng[1:]:
        raise Fail(f"{path.name}: covers [{start:#x},{end:#x}), manifest [{rng[1]:#x},{rng[2]:#x})")
    blob = read_vaddr(data, segs, start, end - start)
    lib = words_of(blob)
    diff = [(a, w, l) for (a, w), l in zip(words, lib) if w != l]
    for a, w, l in diff[:5]:
        print(f"FAIL: {path.name}: {a:#x} listed {w:08x}, library {l:08x}")
    if diff:
        raise Fail(f"{path.name}: {len(diff)} words differ from the library")
    h = hashlib.sha256(blob).hexdigest()
    if rng is not None and h != rng[0]:
        raise Fail(f"{path.name}: bytes sha256 {h}, manifest {rng[0]}")
    print(f"{path.name}: {len(words)} words [{start:#x},{end:#x}), all equal to the library")
    return h, start, end


def main(argv):
    if not argv:
        print(__doc__); return 2
    try:
        data = pathlib.Path(argv[0]).read_bytes()
        segs = load_segments(data)
        libh = hashlib.sha256(data).hexdigest()
        if argv[1:] == ["--update"]:
            rows = [check_listing(f, data, segs, None) + (f.name,) for f in sorted(WHEEL.glob("*.raw.s"))]
            if not rows:
                raise Fail("no listings")
            MANIFEST.write_text("# Manifest of the wheel bytes our listings show (tools/checks/wheel_bytes.py, TRUSTED.md T-11):\n"
                                "# sha256 of libtorch_cpu.so (torch 2.16.0+cpu aarch64 wheel), then per listing:\n"
                                "# sha256 of the function bytes, listing name, start address, end address (exclusive).\n"
                                f"{libh}  libtorch_cpu.so\n"
                                + "".join(f"{h}  {n}  {s:#x}  {e:#x}\n" for h, s, e, n in rows))
            print(f"recorded {MANIFEST}"); return 0
        man = manifest()
        if libh != man["lib"]:
            raise Fail(f"libtorch_cpu.so sha256 {libh}, manifest {man['lib']}")
        if argv[1:2] == ["--listing"]:
            for f in map(pathlib.Path, argv[2:]):
                if f.name not in man["listings"]:
                    raise Fail(f"{f.name} is not in the manifest")
                check_listing(f, data, segs, man["listings"][f.name])
        elif len(argv) == 1:
            have = {f.name for f in WHEEL.glob("*.raw.s")}
            want = set(man["listings"])
            if have - want:  # PLANT (round-4 self-test): a missing listing is no longer reported
                raise Fail(f"listings differ from the manifest: missing {sorted(want - have)}, extra {sorted(have - want)}")
            for name in sorted(want):
                check_listing(WHEEL / name, data, segs, man["listings"][name])
        else:
            print(__doc__); return 2
    except (Fail, OSError, ValueError) as e:
        print(f"FAIL: {e}"); print("wheel_bytes: FAIL"); return 1
    print("wheel_bytes: PASS"); return 0


sys.exit(main(sys.argv[1:]))
