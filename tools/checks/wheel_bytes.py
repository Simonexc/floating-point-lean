#!/usr/bin/env python3
"""Wheel -> bytes link (TRUSTED.md T-11).

Checks that
  1. the given libtorch_cpu.so has the sha256 recorded in kernels/torch_sum/wheel/bytes.sha256;
  2. every instruction word listed in kernels/torch_sum/wheel/*.raw.s (the listings our Lean code
     and the trap scan read) equals the 4 bytes at that virtual address in that library, and the
     listed addresses are contiguous;
  3. the sha256 of each listed function's bytes equals the recorded one.

Usage: wheel_bytes.py LIBTORCH_CPU_SO [--update] [LISTING...]
Exit 0 iff all hold. Fails closed (missing files, empty listings, unmapped addresses).
"""
import hashlib, re, struct, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]
WHEEL = ROOT / "kernels/torch_sum/wheel"
REC = WHEEL / "bytes.sha256"
INSN = re.compile(r"^ *([0-9a-f]+):\s+([0-9a-f]{8})\s")


def loads(data):
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise SystemExit("FAIL: not a little-endian ELF64 file")
    phoff, = struct.unpack_from("<Q", data, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", data, 0x36)
    segs = []
    for i in range(phnum):
        p_type, _, p_offset, p_vaddr, _, p_filesz, _, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + i * phentsize)
        if p_type == 1:  # PT_LOAD
            segs.append((p_vaddr, p_offset, p_filesz))
    return segs


def read(data, segs, addr, n):
    for v, o, sz in segs:
        if v <= addr and addr + n <= v + sz:
            return data[o + addr - v: o + addr - v + n]
    raise KeyError(hex(addr))


def main():
    args = sys.argv[1:]
    if not args:
        raise SystemExit(__doc__)
    lib, update = pathlib.Path(args[0]), "--update" in args
    listings = [pathlib.Path(a) for a in args[1:] if a != "--update"] or sorted(WHEEL.glob("*.raw.s"))
    data = lib.read_bytes()
    segs = loads(data)
    rec = {}
    if REC.exists():
        for line in REC.read_text().splitlines():
            if line and not line.startswith("#"):
                h, name = line.split()
                rec[name] = h
    out, bad = {}, 0
    out["libtorch_cpu.so"] = hashlib.sha256(data).hexdigest()
    if not update and rec.get("libtorch_cpu.so") != out["libtorch_cpu.so"]:
        print(f"FAIL: libtorch_cpu.so sha256 {out['libtorch_cpu.so']}, recorded {rec.get('libtorch_cpu.so')}"); bad = 1
    for f in listings:
        words = [(int(m.group(1), 16), m.group(2)) for m in map(INSN.match, f.read_text().splitlines()) if m]
        if not words:
            print(f"FAIL: {f.name}: no instructions"); bad = 1; continue
        blob, nbad = b"", 0
        for k, (addr, w) in enumerate(words):
            if k and addr != words[k - 1][0] + 4:
                print(f"FAIL: {f.name}: gap before {addr:#x}"); nbad += 1
            try:
                b = read(data, segs, addr, 4)
            except KeyError:
                print(f"FAIL: {f.name}: {addr:#x} not in a loaded segment"); nbad += 1; continue
            if struct.unpack("<I", b)[0] != int(w, 16):
                if nbad < 5:
                    print(f"FAIL: {f.name}: {addr:#x} listed {w}, library {struct.unpack('<I', b)[0]:08x}")
                nbad += 1
            blob += b
        out[f.name] = hashlib.sha256(blob).hexdigest()
        if not update and rec.get(f.name) != out[f.name]:
            print(f"FAIL: {f.name}: function bytes sha256 {out[f.name]}, recorded {rec.get(f.name)}"); nbad += 1
        print(f"{f.name}: {len(words)} words {words[0][0]:#x}..{words[-1][0] + 4:#x}, "
              f"{'all equal to the library' if not nbad else f'{nbad} problems'}")
        bad |= bool(nbad)
    if update:
        REC.write_text("# sha256 of libtorch_cpu.so (torch 2.16.0+cpu aarch64 wheel) and of each listed function's bytes\n"
                       "# (tools/checks/wheel_bytes.py; TRUSTED.md T-11)\n"
                       + "".join(f"{h}  {n}\n" for n, h in out.items()))
        print(f"recorded {REC}")
    print("wheel_bytes:", "FAIL" if bad else "PASS")
    sys.exit(1 if bad else 0)


main()
