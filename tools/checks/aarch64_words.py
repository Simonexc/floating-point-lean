"""Shared helpers for the binary checks (tools/checks/wheel_bytes.py, scan_words.py).

* ELF64 little-endian reading: PT_LOAD mapping (shared libraries) and executable sections (objects).
* The wheel manifest kernels/torch_sum/wheel/bytes.sha256: the recorded libtorch_cpu.so sha256 and,
  for every listing, its function-bytes sha256 and its address range [start, end).
* Listing parsing that fails closed: every non-blank line must be a symbol header or an instruction
  line `addr: word ...`; addresses must be contiguous.
* Word classification from the 32-bit instruction WORD (never from mnemonic text):
  exception-generating class (svc, hvc, smc, brk, hlt, dcps*, tcancel: top byte 0xd4), the permanently
  undefined UDF space (0x0000xxxx), and words a disassembler cannot decode.
"""
import pathlib, re, shutil, struct, subprocess, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
WHEEL = ROOT / "kernels/torch_sum/wheel"
MANIFEST = WHEEL / "bytes.sha256"
INSN = re.compile(r"^ *([0-9a-f]+):\s+([0-9a-f]{8})(\s|$)")
HEADER = re.compile(r"^[0-9a-f]+ <[^>]+>:\s*$")


class Fail(Exception):
    pass


def elf(data):
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise Fail("not a little-endian ELF64 file")
    return data


def load_segments(data):
    elf(data)
    phoff, = struct.unpack_from("<Q", data, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", data, 0x36)
    segs = []
    for i in range(phnum):
        p_type, _, p_offset, p_vaddr, _, p_filesz, _, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + i * phentsize)
        if p_type == 1:
            segs.append((p_vaddr, p_offset, p_filesz))
    if not segs:
        raise Fail("no PT_LOAD segments")
    return segs


def read_vaddr(data, segs, addr, n):
    for v, o, sz in segs:
        if v <= addr and addr + n <= v + sz:
            return data[o + addr - v: o + addr - v + n]
    raise Fail(f"{addr:#x}+{n} is not in a loaded segment")


def exec_sections(data):
    """(name, bytes) of every SHF_EXECINSTR section with contents (relocatable objects)."""
    elf(data)
    shoff, = struct.unpack_from("<Q", data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
    sh = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize) for i in range(shnum)]
    stro = sh[shstrndx][4]
    out = []
    for name, typ, flags, _, off, size, *_ in sh:
        if flags & 0x4 and typ == 1:  # SHF_EXECINSTR, SHT_PROGBITS
            nm = data[stro + name: data.index(b"\0", stro + name)].decode()
            out.append((nm, data[off: off + size]))
    return out


def words_of(blob):
    if len(blob) % 4:
        raise Fail(f"code size {len(blob)} is not a multiple of 4")
    return [struct.unpack_from("<I", blob, k)[0] for k in range(0, len(blob), 4)]


def manifest():
    """{'lib': sha, 'listings': {name: (sha, start, end)}}; fails if missing or malformed."""
    if not MANIFEST.exists():
        raise Fail(f"{MANIFEST} missing")
    lib, listings = None, {}
    for line in MANIFEST.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        f = line.split()
        if len(f) == 2 and f[1] == "libtorch_cpu.so":
            lib = f[0]
        elif len(f) == 4:
            listings[f[1]] = (f[0], int(f[2], 16), int(f[3], 16))
        else:
            raise Fail(f"malformed manifest line: {line!r}")
    if lib is None or not listings:
        raise Fail("manifest lacks the library hash or the listings")
    return {"lib": lib, "listings": listings}


def parse_listing(path):
    """[(addr, word)] of a listing; every non-blank line must be a header or an instruction line."""
    words = []
    for n, line in enumerate(pathlib.Path(path).read_text().splitlines(), 1):
        if not line.strip() or HEADER.match(line):
            continue
        m = INSN.match(line)
        if not m:
            raise Fail(f"{path}:{n}: unrecognised line {line[:60]!r}")
        words.append((int(m.group(1), 16), int(m.group(2), 16)))
    if not words:
        raise Fail(f"{path}: no instructions")
    for k in range(1, len(words)):
        if words[k][0] != words[k - 1][0] + 4:
            raise Fail(f"{path}: gap or overlap before {words[k][0]:#x}")
    return words


def classify(words, objdump):
    """{'trap': [i...], 'udf': [i...], 'undecodable': [i...]} by word; undecodable via the disassembler
    on the raw words (fails closed if it is missing, fails, or does not print one line per word)."""
    res = {"trap": [], "udf": [], "undecodable": []}
    for i, w in enumerate(words):
        if w & 0xFF000000 == 0xD4000000:
            res["trap"].append(i)
        if w & 0xFFFF0000 == 0:
            res["udf"].append(i)
    if shutil.which(objdump) is None:
        raise Fail(f"disassembler {objdump!r} not found")
    with tempfile.NamedTemporaryFile(suffix=".bin") as f:
        f.write(b"".join(struct.pack("<I", w) for w in words)); f.flush()
        p = subprocess.run([objdump, "-D", "-b", "binary", "-m", "aarch64", f.name],
                           capture_output=True, text=True)
    if p.returncode != 0:
        raise Fail(f"{objdump} exited {p.returncode}: {p.stderr.strip()[:200]}")
    lines = [l for l in p.stdout.splitlines() if INSN.match(l)]
    if len(lines) != len(words):
        raise Fail(f"{objdump} printed {len(lines)} instruction lines for {len(words)} words")
    for i, l in enumerate(lines):
        m = INSN.match(l)
        if int(m.group(1), 16) != 4 * i or int(m.group(2), 16) != words[i]:
            raise Fail(f"{objdump} line {i} does not match word {words[i]:08x}: {l!r}")
        # the decode is the text after the word: it must exist, must be a mnemonic (not a data
        # directive such as .word/.long/.byte/.inst, nor any other `.`-directive), and must not be a
        # disassembler's "cannot decode" marker (round 4)
        mn = l[m.end():].strip()
        if (not mn or mn.startswith(".") or not re.match(r"[a-z][a-z0-9.]*\b", mn)
                or re.search(r"\.inst|\.word|\.long|\.byte|\.short|\.hword|undefined|<unknown>|\(bad\)|\budf\b", mn)):
            res["undecodable"].append(i)
    return res
