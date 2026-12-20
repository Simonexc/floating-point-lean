#!/usr/bin/env python3
"""torch.sum dispatch / FZ probe for the ARM runner. Prints one JSON document on stdout.

Usage: python3 tools/wheel/dispatch_probe.py            (parent: spawns children)
       python3 tools/wheel/dispatch_probe.py --child    (internal)

The parent records the environment, then runs one child per ATEN_CPU_CAPABILITY setting
(unset, "default", "sve128", "sve256"); each child reports the capability torch chose, the
thread count, torch.sum results (binary32 bit patterns, hex) on adversarial inputs with 1 thread
and with the default thread count, a Python reference of the NEON/SVE128 schedule
(SumKernel.cpp vectorized_inner_sum at 3136e671, ilp_factor 8, tail_ilp_factor 2, 4 lanes),
and flush-to-zero facts (FPCR read via a 2-instruction mmap'd stub, subnormal survival before
and after torch.set_flush_denormal(True)).
Needs only torch (no numpy).
"""
import json
import os
import platform
import random
import struct
import subprocess
import sys

CAPS = [None, "default", "sve128", "sve256"]


# ---------------------------------------------------------------- binary32 helpers
def bits(x: float) -> str:
    return struct.pack(">f", x).hex()


def f32(x: float) -> float:
    """Round a double to binary32 (RNE). Exact for a+b of two binary32 (double rounding is
    innocuous since 53 >= 2*24+2)."""
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return float("inf") if x > 0 else float("-inf")


def from_bits(h: int) -> float:
    return struct.unpack("<f", struct.pack("<I", h))[0]


def add(a, b):
    return f32(a + b)


def ceil_log2(x):
    return 1 if x <= 2 else (x - 1).bit_length()


# ---------------------------------------------------------------- reference schedules
def multi_row_sum(rows, nrows, zero, vadd):
    """SumKernel.cpp:374-439. rows[i][k] is the k-th (vector) element of row i."""
    size = len(rows)
    num_levels = 4
    lp = max(4, ceil_log2(size) // num_levels)
    step = 1 << lp
    mask = step - 1
    acc = [[zero for _ in range(nrows)] for _ in range(num_levels)]
    i = 0
    while i + step <= size:
        for _ in range(step):
            for k in range(nrows):
                acc[0][k] = vadd(acc[0][k], rows[i][k])
            i += 1
        for j in range(1, num_levels):
            for k in range(nrows):
                acc[j][k] = vadd(acc[j][k], acc[j - 1][k])
                acc[j - 1][k] = zero
            if i & (mask << (j * lp)):
                break
    while i < size:
        for k in range(nrows):
            acc[0][k] = vadd(acc[0][k], rows[i][k])
        i += 1
    for j in range(1, num_levels):
        for k in range(nrows):
            acc[0][k] = vadd(acc[0][k], acc[j][k])
    return acc[0]


def model_inner(xs, lanes=4, ilp=8, tail_ilp=2):
    """vectorized_inner_sum (SumKernel.cpp:462-518), size1 = 1, then CastStoreAccumulate into 0."""
    n = len(xs)
    vzero = tuple([0.0] * lanes)

    def vadd(a, b):
        return tuple(add(p, q) for p, q in zip(a, b))

    vecs = [tuple(xs[lanes * i:lanes * i + lanes]) for i in range(n // lanes)]
    vec_size = len(vecs)
    size_ilp = vec_size // ilp
    rows = [vecs[ilp * r:ilp * r + ilp] for r in range(size_ilp)]
    ps = multi_row_sum(rows, ilp, vzero, vadd)
    i = size_ilp * ilp
    while i + tail_ilp <= vec_size:
        for h in range(tail_ilp):
            ps[h] = vadd(ps[h], vecs[i + h])
        i += tail_ilp
    for k in range(tail_ilp, ilp, tail_ilp):
        for h in range(tail_ilp):
            ps[h] = vadd(ps[h], ps[k + h])
    final = 0.0
    for k in range(i * lanes, n):
        final = add(final, xs[k])
    for h in range(tail_ilp):
        for v in ps[h]:
            final = add(final, v)
    return add(0.0, final)


def model_row_sum(xs):
    """n < 4: row_sum<float, ilp 4> (SumKernel.cpp:441-460) then store into 0."""
    n = len(xs)
    size_ilp = n // 4
    rows = [tuple(xs[4 * r:4 * r + 4]) for r in range(size_ilp)]
    ps = multi_row_sum(rows, 4, 0.0, add)
    for i in range(size_ilp * 4, n):
        ps[0] = add(ps[0], xs[i])
    for k in range(1, 4):
        ps[0] = add(ps[0], ps[k])
    return add(0.0, ps[0])


def model(xs, variant):
    if len(xs) < (8 if variant == "sve256" else 4):
        return model_row_sum(xs)
    if variant == "sve256":
        return model_inner(xs, lanes=8, ilp=4, tail_ilp=1)
    return model_inner(xs)


# ---------------------------------------------------------------- inputs
def cases():
    T = 16777216.0
    out = {
        "astra8": [T, 1, 0, 0, -T, 0, 0, 0],
        "astra8_rev": [-T, 0, 0, 0, T, 1, 0, 0],
        "n1": [1.5],
        "n3": [T, 1.0, 1.0],
        "n4_tie": [T, 1, 1, 1],
        "astra16": [T, 1, 0, 0, -T, 0, 0, 0] * 2,
        "astra32": [T, 1, 0, 0, -T, 0, 0, 0] * 4,
        "astra40": [T, 1, 0, 0, -T, 0, 0, 0] * 5,
        "astra100": ([T, 1, 0, 0, -T, 0, 0, 0] * 13)[:100],
        "tail7_n39": [T] + [1.0] * 38,
        "ones_513": [1.0] * 513,
        "signed_zero_neg": [-0.0] * 9,
    }
    rng = random.Random(20261221)
    for n in (5, 33, 95, 96, 97, 127, 512, 513, 1000, 4096, 16 * 32 + 7, 32768 - 1, 65536 + 9, 200003):
        xs = []
        for _ in range(n):
            e = rng.randint(-30, 30)
            xs.append(f32(rng.choice((-1, 1)) * rng.random() * 2.0 ** e))
        out[f"rand_{n}"] = xs
    out["mixed_mag_4099"] = [f32((1e8 if i % 97 == 0 else 1.0) * (-1) ** i + i * 1e-3) for i in range(4099)]
    return out


# ---------------------------------------------------------------- FPCR / FZ
def read_fpcr():
    """Run `mrs x0, fpcr; ret` from an executable mmap. Returns int or an error string."""
    if platform.machine() not in ("aarch64", "arm64"):
        return "n/a (not aarch64)"
    try:
        import ctypes
        import mmap
        code = struct.pack("<II", 0xD53B4400, 0xD65F03C0)
        buf = mmap.mmap(-1, mmap.PAGESIZE, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
        buf.write(code)
        addr = ctypes.addressof(ctypes.c_char.from_buffer(buf))
        fn = ctypes.CFUNCTYPE(ctypes.c_uint64)(addr)
        return fn()
    except Exception as e:  # noqa: BLE001
        return f"error: {e!r}"


def fz_facts(torch):
    sub = from_bits(0x00000001)  # smallest subnormal
    sub2 = 1e-40
    r = {}
    r["fpcr_after_import"] = read_fpcr()

    def snap(tag):
        t = torch.tensor([sub2], dtype=torch.float32)
        r[f"{tag}_mul1"] = bits((t * 1.0).item())
        r[f"{tag}_sum_sub_x64"] = bits(torch.tensor([sub] * 64, dtype=torch.float32).sum().item())
        r[f"{tag}_sum_sub_x3"] = bits(torch.tensor([sub] * 3, dtype=torch.float32).sum().item())
        r[f"{tag}_fpcr"] = read_fpcr()

    snap("before")
    r["set_flush_denormal_true_returned"] = bool(torch.set_flush_denormal(True))
    snap("fz_on")
    r["set_flush_denormal_false_returned"] = bool(torch.set_flush_denormal(False))
    snap("after_off")
    return r


# ---------------------------------------------------------------- child / parent
def child():
    import torch
    res = {
        "env_ATEN_CPU_CAPABILITY": os.environ.get("ATEN_CPU_CAPABILITY"),
        "capability": torch.backends.cpu.get_cpu_capability(),
        "num_threads_default": torch.get_num_threads(),
        "fz": fz_facts(torch),
    }
    cap = res["capability"].lower()
    variant = "sve256" if cap == "sve256" else ("avx" if cap.startswith("avx") else "neon")
    out = {}
    default_threads = torch.get_num_threads()
    for name, xs in cases().items():
        t = torch.tensor(xs, dtype=torch.float32)
        xs32 = [float(v) for v in t.tolist()]
        torch.set_num_threads(1)
        s1 = t.sum().item()
        torch.set_num_threads(default_threads)
        sd = t.sum().item()
        m = model(xs32, variant) if variant != "avx" else None
        out[name] = {
            "n": len(xs),
            "sum_1thread": bits(s1),
            "sum_default_threads": bits(sd),
            "py_model": None if m is None else bits(m),
            "model_match_1thread": None if m is None else bits(m) == bits(s1),
        }
    res["py_model_variant"] = variant
    res["sums"] = out
    print(json.dumps(res))


def parent():
    import torch
    info = {
        "torch_version": torch.__version__,
        "git_version": torch.version.git_version,
        "python": sys.version.split()[0],
        "machine": platform.machine(),
        "num_threads": torch.get_num_threads(),
        "capability_in_parent": torch.backends.cpu.get_cpu_capability(),
    }
    try:
        info["sve_default_vector_length_bytes"] = open("/proc/sys/abi/sve_default_vector_length").read().strip()
    except OSError as e:
        info["sve_default_vector_length_bytes"] = f"unavailable: {e.strerror}"
    try:
        feats = [l for l in open("/proc/cpuinfo") if l.startswith(("Features", "CPU part", "CPU implementer"))]
        info["cpuinfo"] = sorted(set(l.strip() for l in feats))
    except OSError:
        pass
    runs = {}
    for cap in CAPS:
        env = dict(os.environ)
        env.pop("ATEN_CPU_CAPABILITY", None)
        if cap is not None:
            env["ATEN_CPU_CAPABILITY"] = cap
        p = subprocess.run([sys.executable, os.path.abspath(__file__), "--child"], env=env,
                           capture_output=True, text=True, timeout=1800)
        key = cap or "unset"
        try:
            runs[key] = json.loads(p.stdout)
        except json.JSONDecodeError:
            runs[key] = {"error": p.stdout[-2000:]}
        runs[key]["stderr_tail"] = p.stderr[-1500:]
        runs[key]["returncode"] = p.returncode
    # Cross-variant comparison of 1-thread results.
    names = list(cases().keys())
    cmp = {}
    for a in runs:
        for b in runs:
            if a < b and "sums" in runs[a] and "sums" in runs[b]:
                diff = [n for n in names if runs[a]["sums"][n]["sum_1thread"] != runs[b]["sums"][n]["sum_1thread"]]
                cmp[f"{a}_vs_{b}"] = diff
    info["runs"] = runs
    info["diff_1thread_between_settings"] = cmp
    print(json.dumps(info, indent=1))


if __name__ == "__main__":
    child() if "--child" in sys.argv else parent()
