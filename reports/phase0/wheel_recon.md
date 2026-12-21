# Phase 0, item 0.2: which `torch.sum` code really runs (wheel reconnaissance)

Date: 2026-12-20 (VM, x86-64). Everything below is from the shipped wheel bytes and the sources at the
wheel's git commit, unless marked *(not tested here)*. The hardware-side facts still need the runner
probe (`tools/wheel/dispatch_probe.py`, section 6).

## 1. Pinned artefacts

| Item | Value |
|---|---|
| Wheel | `torch-2.16.0+cpu-cp312-cp312-manylinux_2_28_aarch64.whl` from `https://download.pytorch.org/whl/cpu` |
| Wheel sha256 | `674cea895e38e9fe44baeb95554083576266e5a3aaa8edf67d2b1d89439dc03e` (matches the index's `#sha256=`) |
| `torch/version.py` | `__version__ = '2.16.0+cpu'`, `git_version = '3136e671b6655d0fc6b0ac390914ce030fdb473c'` |
| `torch/lib/libtorch_cpu.so` sha256 | `342e7ba0e4ea94b2739703daeaed0c535b0b4a11f2fa76ec1f495fa069457072`, GNU build-id `6df68595d657cd64b52c702cffde41e6d957ebaa` |
| Compiler (`.comment`) | `GCC: (GNU) 13.3.1 20240611 (Red Hat 13.3.1-2)` (plus GCC 8.5.0 from the CRT objects) |
| Symbols | full `.symtab` present (local anonymous-namespace symbols included), so every kernel instance is reachable by name |

Other Python tags (cp311, cp313, cp314, cp315 and the free-threaded builds) exist on the index. We
checked only cp312, which is the runner's Python 3.12. `libtorch_cpu.so` should be the same across
tags, but we have not verified that.

Reproduce: `tools/wheel/extract.sh` (download, sha check, unpack, `nm`, dispatch-table check,
disassembly into `kernels/torch_sum/wheel/`), then `tools/wheel/check_alphaproof.sh` (AlphaProof
decode/eval check, section 5). Sources used are under `.lake/work/torch_src/` (not committed). They
were fetched from `raw.githubusercontent.com/pytorch/pytorch/3136e671…/`.

## 2. Source facts at 3136e671 (checked against the files, not taken from the reviews)

`aten/src/ATen/native/cpu/SumKernel.cpp` (796 lines):
- `sum_kernel_impl` (721–736) dispatches float types to `cascade_sum<IdentityMap, scalar_t>` (734).
- In `cascade_sum` (601–719), for `IdentityMap` the output is zeroed with
  `iter.output_base().fill_(out_t(0))` (707), followed by `iter.parallel_reduce(loop)` (708). The
  `numel()==1` all-reduce block (678–706) is only for non-identity maps (nansum excluded; norm/powsum).
- `loop` lambda (605–676): swaps dims so the reduction is first (613–617). For contiguous inner input
  with `in_strides[0]==sizeof(float)` and `size0 >= Vectorized<float>::size()` it calls
  `vectorized_inner_sum` (653–660). The other paths are `vectorized_outer_sum` (661–668),
  `scalar_inner_sum` (669–671) and `scalar_outer_sum` (672–675). For float, `acc_t` is float
  (`acc_type<float,true>`). `InnerSumCastLoadPolicy<vec_t,vec_t>` = plain `LoadPolicy<Vectorized<float>>`
  (111–114), and `ScalarLoadPolicy` = `CastLoadPolicy<float,float>` = plain load (83–86).
- `vectorized_inner_sum` (462–518):
  - `#if defined(__aarch64__) && !defined(CPU_CAPABILITY_SVE256)` gives `ilp_factor=8,
    tail_ilp_factor=2`; otherwise `4,1` (473–479).
  - Then the cascade over `size_ilp = (size0/lanes)/ilp` rows (481, 488–489), the remaining vectors in
    pairs (491–496), and the accumulator merge `ps[h] += ps[k+h]` for k = 2,4,6 (498–502).
  - Then the scalar tail into `final_acc = 0` (504–507), at most 7 elements on NEON.
  - Then the partial lanes are added in lane order (509–515). Last comes `*out += final_acc`
    (`CastStoreAccumulate`, 309–315; called at 516).
- `multi_row_sum` (374–439): `num_levels=4`, `level_power = max(4, CeilLog2(size)/4)` (380–385). The
  cascade is at 392–418, with the `(i & mask)` break at 413–416. The remainder is at 420–428 and the
  final `acc[0] += acc[j]`, j = 1..3, at 430–437.
- `row_sum` (441–460, `ilp_factor=4`) is used only by the scalar paths. With `n < 4` a 1-D sum goes
  through it.
- `aten/src/ATen/native/cpu/utils.h:137-143`: `CeilLog2(x) = 1` for `x <= 2`, else `bit_width(x-1)`.

The review claims hold. Astra's line numbers for the 8×4 accumulators (473–516), the cascade (393–438),
`*ptr += value` (313) and `fill_(0)` (707) are correct. Path selection is 653–675 (Astra wrote 645–675;
644–651 are type aliases). One correction to Fable round 2 (§3): SVE-128 machines do **not** fall back to
DEFAULT. They dispatch `SVE128`. But `SVE128`'s SumKernel is the same NEON `ilp_factor=8` source (see
below), so the algorithm is the same.

Vectorized<float> per capability:
- `vec_base.h:72-82`: `VECTOR_WIDTH 16` for `__aarch64__ && !CPU_CAPABILITY_SVE256`.
- `vec128/vec128.h:6-15`: the NEON `vec128_float_neon.h` is included unless SVE256.
- `vec256/vec256.h:12-13`: only `CPU_CAPABILITY_SVE256` uses the SVE `Vectorized` (`sve/vec_float.h`).
- **So DEFAULT and SVE128 both use 4-lane NEON `Vectorized<float>`, and SVE256 uses 8-lane SVE.**

Per-capability compile flags (`cmake/Codegen.cmake`):
- `OPT_FLAG = -O3` (67).
- DEFAULT gets `${OPT_FLAG}` only (375–376).
- SVE256 gets `-march=armv8-a+sve+bf16 -D__ARM_FEATURE_BF16 -msve-vector-bits=256`, and SVE128 the same
  with `-msve-vector-bits=128` (440–446, guarded by `CXX_SVE256_FOUND`).
- Every `native/cpu/*.cpp` is compiled once per capability with `-DCPU_CAPABILITY=X
  -DCPU_CAPABILITY_X` (453–490).

## 3. The kernel in `libtorch_cpu.so`

The dispatch table was checked from the relocations:

| Stub slot (`.data`) | `R_AARCH64_RELATIVE` target |
|---|---|
| `DispatchStub<…sum_stub…>::DEFAULT` @ `0xb6e3e08` | `0x4fee6f0` = `sum_kernel_impl` (DEFAULT TU), size 0x7a8 |
| `…::SVE128` @ `0xb6dbef8` | `0x340a370` = `sum_kernel_impl` (SVE128 TU), size 0x7a8 |
| `…::SVE256` @ `0xb6dfe88` | `0x41a9980` = `sum_kernel_impl` (SVE256 TU), size 0x7a8 |

Call chain (float32, contiguous 1-D, one thread):
1. `sum_kernel_impl` calls `TensorBase::fill_` and `TensorIteratorBase::parallel_reduce` (both via PLT).
   `parallel_reduce` → `serial_for_each`, which calls the `cascade_sum<IdentityMap,float,float>` loop
   through `c10::function_ref::callback_fn` (mangled
   `_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll`,
   three local copies).
2. In DEFAULT and SVE128 the callback ends the contiguous-inner path with a **tail call (`b`)** to a
   separate, non-inlined `vectorized_inner_sum` instance. The frame is already restored, and the
   arguments are `x0=data, x1=in_strides[1], x2=out_stride, x3=size0, x4=size1` (SVE128: `0x33f74b0..0x33f74d4`).
3. In SVE256, `vectorized_inner_sum<float>` is **inlined** into the callback. There is no separate
   symbol.

| Variant | Function (callback for the contiguous inner float sum) | Address range | Size | Callees / PLT / GOT |
|---|---|---|---|---|
| DEFAULT | `vectorized_inner_sum<float, InnerSumCastLoadPolicy<DEFAULT::Vectorized<float>,…>, CastLoadPolicy<float,float>, CastStoreAccumulate<float,float>>` (`_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll`) | `0x4fc2720–0x4fc2ca8` | 0x588 (354 insns) | none: leaf, only internal branches, no `adrp`/PLT/GOT, no literal loads |
| SVE128 | same with `SVE128::Vectorized<float>` (`…vec6SVE12810VectorizedIfEES7_…`) | `0x33dc3b0–0x33dc974` | 0x5c4 (369 insns) | none: leaf, as above |
| SVE256 | inlined into `callback_fn<cascade_sum<IdentityMap,float,float>…>` | `0x41a3b20–0x41a5238` | 0x1718 (1478 insns, whole callback) | 4 `bl` sites, all to `multi_row_sum<float,4,CastLoadPolicy<float,float>>` @`0x4178580` (scalar paths, not the contiguous one) |
| (glue) DEFAULT / SVE128 callbacks | `callback_fn<…cascade_sum…>` | `0x4fdc2c0–0x4fdc718` / `0x33f70c0–0x33f7518` | 0x458 each | `bl multi_row_sum<float,4>` (scalar path); tail calls to `vectorized_inner_sum` / `vectorized_outer_sum` |

**The DEFAULT and SVE128 callbacks are clean leaf functions**, entered with a standard AAPCS64 frame
and reachable by symbol (or by a `placed` load of the 0x588/0x5c4 bytes). They need no relocation
processing.

Structure of the DEFAULT/SVE128 functions (both have the same structure; DEFAULT addresses):
- Main cascade loop body `0x4fc2890–0x4fc28d0`: 2×`ldp q`, 4×`ldur q`, 8×`fadd v.4s` per 32 floats.
- Level-propagation adds (8 `fadd v.4s` per level) follow it. Then come the remainder rows (`0x4fc29e0`),
  the final level merge, the pair-tail loop (`0x4fc2aa0`, 2×`fadd v.4s` per 8 floats) and the
  accumulator merge.
- The **scalar tail** is next.
  - DEFAULT, `0x4fc2ae8–0x4fc2af4`: `ldr s, [x], #4; fadd s1, s1, s2`.
  - SVE128, `0x33dc7a0–0x33dc7b8`, is auto-vectorised by GCC with SVE: `whilelo p0.s, xzr, x5`, then the
    loop `ld1w {z3.s}, p0/z, [x6, x0, lsl #2]; add x0, x0, #4; fadda s2, p0, s2, z3.s; whilelo`.
    `FADDA` is the strictly ordered reduction, so the order of additions is unchanged.
  - The loop steps by a constant 4 elements, so **it is correct only for VL = 128**. Dispatch guarantees
    that (section 6), and a proof must assume it (`sve.vlLen = 0`, AlphaProof's default).
- Lane extraction: 6×`mov s, v.s[i]`. Then come 9 or 10 scalar `fadd s` in the source order (lanes
  of ps[0], then ps[1]). Last are `ldr s3,[out]` and `fadd s0, s3, s0`, then `str s0`.

The compiled code swaps operands in a few commutative adds. *Correction (after `l1_model.md` and the
hardware conformance run):* there are 7 swaps: `fadd v3.4s, v5.4s, v3.4s` for `ps[1] += ps[3]`, and
`f += lane` for lanes 1–3 of both accumulators (6 scalar adds). `*out += f` (`fadd s0, s3, s0`, with
`s3 = *out`) is in source order. The earlier list here (3 swaps, including `*out += acc`) was wrong;
the `neonWheel` model encodes the corrected order and matches hardware on 1,045,293 cases, NaN payloads
included.

This does not change any value except **which NaN payload propagates** when both operands are NaN.
A bit-exact L1 model must use the binary's operand order if NaN payloads are in scope.

Listings: `kernels/torch_sum/wheel/{vis_float_DEFAULT,vis_float_SVE128,cascade_sum_float_loop_{DEFAULT,SVE128,SVE256}}{.s,.raw.s}`.
They are produced with `llvm-objdump -d --mattr=+sve,+sve2` (with and without raw words) and are each
under 85 KB.

### Important consequence: all three aarch64 variants use the same order of additions

NEON with 4 lanes × `ilp_factor` 8 / tail 2 processes rows of 32 floats. Accumulator `k` covers
floats `4k..4k+3` of every row, and the pair-tail covers vectors (`2j`, `2j+1`). This is lane-for-lane
the same as SVE256's 8 lanes × `ilp_factor` 4 / tail 1. The two NEON accumulators of a pair are one
8-lane vector. The scalar tail (`n mod 8` elements, after a possible odd leftover vector) and the final
lane order (ps[0] lanes 0..3, ps[1] lanes 0..3) are also identical. That was the point of PyTorch commit
5ee61255 ("match AVX2/SVE256").

Evidence:
- The Python reference in `dispatch_probe.py` (NEON 4×8/2 and SVE256 8×4/1 versions) gives identical
  results on 3000 adversarial and 200 random vectors.
- x86 `torch==2.16.0+cpu` on this VM, with `ATEN_CPU_CAPABILITY=default` (8-lane generic `Vectorized`,
  ilp 4) **and** with AVX512 as detected, matches the NEON reference bit for bit on all 27 probe cases.
  This includes n = 200003, single thread.
- A 16-lane ilp-4 model does *not* match on 15 of them, so the cases do discriminate.
- (The AVX512 result matching suggests SumKernel's AVX512 slot runs 8-lane code. Not investigated; not
  relevant.)

So on aarch64, DEFAULT, SVE128 and SVE256 should give the same bits for a contiguous float32 sum,
up to NaN-payload choice. The runner probe checks DEFAULT against SVE128. **One L1 schedule model
covers all three. Only the T1 binary refinement differs.**

## 4. Instruction forms (the float32 sum callbacks)

A form is the mnemonic plus operand shape. Counts are static instruction counts. Full tables:
`kernels/torch_sum/wheel/alphaproof_forms.md` (generated) and `…/insn_forms.txt`.

| Form | DEFAULT vis (354) | SVE128 vis (369) | SVE256 callback (1478) | AlphaProof |
|---|---:|---:|---:|---|
| `fadd V.4s, V.4s, V.4s` | 72 | 72 | – | **decoded, REJECTED by the evaluator** (`simdThreeSame vector-FP FADD … not modeled`) |
| `fadd S, S, S` | 10 | 9 | 87 | supported |
| `fadda S, P, S, Z.s` (SVE) | – | 1 | 4 | **MISSING** (`decode` = none: "unsupported SVE instruction (insn 0x65982062)") |
| `whilelo P.s, XZR, X` / `whilelo P.s, X, X` | – | 1 / 1 | 1 / 1 | supported |
| `ld1w { Z.s }, P/z, [X, X, lsl #2]` | – | 1 | 1 | supported |
| `fadd Z.s, Z.s, Z.s` (SVE unpredicated) | – | – | 104 | supported |
| `ld1w { Z.s }, P/z, [X]` / `[X, #imm, mul vl]` | – | – | 14 / 12 | supported |
| `ld1rw`, `insr Z.s, S`, `lastb S, P, Z.s`, `mov Z.s, Z.s[i]`, `mov Z.d, Z.d`, `mov Z.s, #imm`, `ptrue P.b, vl32`, `pfalse`, `mov P.b, P.b` | – | – | 3, 21, 6, 18, 156, 24, 6, 3, 1 | supported |
| `ldp Q, Q, [X]` / `[X, #imm]` / `[SP, #imm]`; `stp Q, Q, [SP, #imm]` | 3/2/4; 4 | 3/2/4; 4 | – | supported |
| `ldur Q, [X, #-imm]` | 8 | 8 | – | supported |
| `ldr S, [X]`, `ldr S, [X], #imm`, `str S, [X]` | 1, 1, 1 | 1, –, 1 | 19, –, 12 (+ reg-offset forms) | supported |
| `mov S, V.s[i]` (DUP element, scalar) | 6 | 6 | 18 | supported |
| `mov V.16b, V.16b`, `movi V.4s, #0`, `movi V.2s, #0` | 115, 8, 1 | 115, 8, 2 | –, –, 2 | supported |
| `ldp/stp D, D, [SP, #imm]` (callee-saved d8–d15) | 4/4 | 4/4 | 2/2 | supported |
| `fmov D, X`, `fmov W, S`, `ushr D, D, #imm` | – | – | 16, 16, 8 | supported |
| Integer, branch and frame forms: `add`/`sub` (imm, reg, shifted), `and #imm`, `asr`, `lsl`/`lsr` (imm and reg), `clz`, `sbfx`, `sxtw`, `neg`, `csel`, `cmp` (W/X, imm, reg, shifted), `tst`, `mov` (imm, reg, SP), `b`, `b.{ge,gt,le,lt,ne}`, `ret`, `nop`, `ldp`/`stp` X (offset, pre/post-index), `ldr`/`str X, [SP, #imm]` | 34 forms | 37 forms | ~50 forms | all supported |
| **Unsupported forms** | **1** | **2** | **1** | |

The DEFAULT and SVE128 `cascade_sum` loop callbacks (glue, 47 forms each) are fully supported.

Extra forms checked (`tools/wheel/probe_forms.s`):

| Status | Forms |
|---|---|
| Supported | `faddp s0, v1.2s` and `faddp d0, v1.2d` (scalar pairwise); `faddv s0, p0, z1.s` (SVE, tree order via `loopFpReduceTree`); SVE `fadd z.s` predicated and unpredicated (both `fpAdd fmt .RNE`, `SveEvalFp.lean:99-111`); `dup v.4s, v.s[0]`; `ld1 {v.4s}` |
| Rejected | vector `fadd v.2s/.4s/.2d`, vector `faddp v.4s`, `fmla v.4s` |
| Missing | `fadda` |

Method:
- Every distinct 32-bit word of the five listings (1673 words) was run through `Arm64.decode`, then
  through `Arm64.execInstPure` on a test state: all memory mapped rw, GPRs = 0x1000, V registers = 1.0f
  lanes, P registers all-true, VL = 128.
- Run with `lake env lean` (4.4 s, 852 MB peak RSS). Scripts: `tools/wheel/alphaproof_check.py`,
  `tools/wheel/form_table.py`, `tools/wheel/check_alphaproof.sh`.
- Here "supported" only means it decodes and the evaluator does not raise `.Exception` on that state. It
  does **not** validate the semantics. That is the job of cosim.
- Where the rejection happens:
  - `AsmCore/Pure/SimdOps.lean:414-426` (`simdThreeSameFpMnemonic`) and `:520-523` (the error in
    `evalSimdThreeSameExt`);
  - the SVE decoder has no `FADDA` case (`Arm64/Trusted/ISA/SveDecode.lean`, FP reductions at
    1097–1103 cover FADDV/FMAXNMV/FMINNMV/FMAXV/FMINV only);
  - `execSveInst` falls through to `.Exception "unimplemented SVE instruction"` (`SveEval.lean`).
- `Arm64/Trusted/ISA/README.md` still lists SVE as out of scope, but `SveDecode`/`SveEval*` exist and are
  wired into `decode` (`Decode.lean:1296-1300`) and `execInstPure` (`Eval.lean:2828-2829`).
- Predicated `LD1W` checks permissions only for active elements (`SveEvalMem.lean:280-300`), as the
  architecture requires.

## 5. Dispatch

`aten/src/ATen/native/DispatchStub.cpp`, `compute_cpu_capability` (26–123), aarch64 wheel
(`HAVE_SVE_CPU_DEFINITION` is defined: SVE128/SVE256 stub slots exist):
- **With `ATEN_CPU_CAPABILITY` set** (37–63, 77–80):
  - `sve256`/`sve128`/`sve` are honoured only if `cpuinfo_get_max_arm_sve_length()` equals the
    requested length **and** `cpuinfo_has_arm_bf16()`. Otherwise there is a warning and DEFAULT.
  - **`default` returns DEFAULT** (77–79). The SVE block does not handle `"default"` and falls through
    to it.
  - Any other value gives a warning and auto-detection.
- **Auto-detection** (110–117): if `cpuinfo_has_arm_sve() && cpuinfo_has_arm_bf16()`, VL 256 → SVE256
  and VL 128 → SVE128. Everything else → DEFAULT (122). That includes no SVE, no BF16, and any other VL
  such as 512 (A64FX).
- Slot selection (337–351): an empty SVE slot falls back to DEFAULT. `sum_stub` has all three slots
  filled (section 3).

| Machine | SVE VL / BF16 | Capability → sum code |
|---|---|---|
| GitHub `ubuntu-24.04-arm` (Neoverse-N2) | 128 / yes | SVE128 (reported by the runner) → `0x33dc3b0` |
| AWS Graviton4 (Neoverse-V2), NVIDIA Grace (V2) | 128 / yes | SVE128 *(not tested here)* |
| AWS Graviton3 (Neoverse-V1) | 256 / yes | SVE256 → inlined callback `0x41a3b20` *(not tested here)* |
| AWS Graviton2, Ampere Altra (Neoverse-N1); AmpereOne | no SVE | DEFAULT → `0x4fc2720` *(not tested here; AmpereOne SVE absence from public specs)* |
| any, with `ATEN_CPU_CAPABILITY=default` | – | DEFAULT |

Does SVE128 differ from DEFAULT?
- Same source.
- `Vectorized<float>` is 4-lane NEON in both. `ilp_factor` is 8 and `tail_ilp_factor` is 2 in both
  (SVE128 does not define `CPU_CAPABILITY_SVE256`).
- The **only** SVE instructions in the SVE128 sum callback are the 4 in the scalar tail, which GCC
  auto-vectorised: `whilelo` ×2, `ld1w`, `fadda`.
- The rest differs only in register allocation and scheduling (normalised diff: the FP structure is
  identical).
- SVE256 uses 8-lane SVE `Vectorized<float>`, with `ilp_factor` 4 and `tail_ilp_factor` 1. As shown
  in section 3 it has the same order of additions.

Threads (`TensorIteratorReduce.cpp:24-37`):
- `parallel_reduce` iterates serially iff `numel < GRAIN_SIZE (32768)` **or** `get_num_threads()==1`
  **or** it is already inside a parallel region.
- Otherwise, for a scalar output, it uses `two_pass_reduction` (39–41, 43ff): per-thread partials, then
  a second reduction.
- The x86 run shows that 1-thread and multi-thread results differ at n = 65545 and 200003, as expected.

Probe for the runner: `tools/wheel/dispatch_probe.py`.
- It needs only torch, with no numpy.
- The parent prints JSON:
  - torch and git version, `/proc/cpuinfo` features and CPU part, `/proc/sys/abi/sve_default_vector_length`;
  - one child each for `ATEN_CPU_CAPABILITY` ∈ {unset, `default`, `sve128`, `sve256`}. Each child reports
    the capability, the default thread count, FZ facts, and for 27 inputs: `torch.sum` bits with 1 thread
    and with the default threads, and the Python reference schedule bits;
  - a cross-setting diff of the 1-thread results.
- Inputs: Astra's `[2^24,1,0,0,-2^24,0,0,0]` and variants, n = 1, 3, 4, 16, 32, 39, 40, 100, 513,
  random n ∈ {5, 33, 95, 96, 97, 127, 512, 513, 519, 1000, 4096, 32767, 65545, 200003}, and a
  mixed-magnitude n = 4099.
- Tested end-to-end on x86 (`.lake/work/wheel/probe_x86.json`), where all model matches are true.
- Expected on N2:
  - unset → SVE128; `default` → DEFAULT; `sve128` → SVE128;
  - `sve256` → warning and DEFAULT;
  - all 1-thread sums identical across settings and equal to `py_model`;
  - `astra8` = `00000000`. The pre-5ee61255 4-lane code would give 1.0.

## 6. Flush-to-zero policy

- `torch.set_flush_denormal(on)` → `Context::setFlushDenormal` (`Context.cpp:973-974`) →
  `at::cpu::set_flush_denormal`. On aarch64 (`FlushDenormal.cpp:31-69`) it does read-modify-write of
  `FPCR.FZ` (bit 24) with `mrs`/`msr fpcr` **on the calling thread only**. The function returns true.
  Threads already running in the OpenMP pool are not changed. Off by default.
- In the shipped binaries, `msr fpcr` appears only in:
  - `at::cpu::set_flush_denormal` (`0x15c71e0`);
  - 47 pthreadpool entry points (`pthreadpool_parallelize_*`, `thread_main`). These save FPCR, set
    `FZ|FZ16` (`orr #0x1000000`, `orr #0x80000`) **only if `flags & PTHREADPOOL_FLAG_DISABLE_DENORMALS`**,
    and restore FPCR after the job. This is the XNNPACK/NNPACK path, not `torch.sum`.
- No `msr fpcr` in `libc10`, `libgomp`, `libopenblas`, `libarm_compute`, `libtorch_python` or `_C`.
- The only caller of `setFlushDenormal` is `THPModule_setFlushDenormal` (the Python API). No torch
  Python module calls `set_flush_denormal` at import.
- So by default `FPCR = 0` (the Linux initial value, RNE, FZ = 0, DN = 0) during `torch.sum`. This
  matches AlphaProof's pinned `FPCR = 0` (any nonzero `msr fpcr` fails closed in their model).
- The probe confirms it on hardware:
  - it reads FPCR directly through an mmap'd `mrs x0, fpcr; ret` stub, after import and around
    `set_flush_denormal(True/False)`;
  - it records whether `1e-40 * 1` and sums of 3 and 64 copies of the smallest subnormal survive.
  - On x86 the same probe shows that subnormals survive by default and are flushed after
    `set_flush_denormal(True)`.
- Scope statement: "default FPCR; `torch.set_flush_denormal(True)` is out of scope".

## 7. Recommendation (flagship variant)

The rule says to prefer SVE128 if AlphaProof supports its instructions, and otherwise to use DEFAULT
under `ATEN_CPU_CAPABILITY=default`.

Unsupported instruction forms in the float32 sum callback:

| Variant | Unsupported forms |
|---|---|
| DEFAULT | **1**: `fadd v.4s` (vector FADD, decoded but rejected) |
| SVE128 | **2**: `fadd v.4s` plus SVE `fadda s, p, s, z.s` (not decoded) |
| SVE256 | **1**: `fadda`. Its vector adds are SVE `fadd z.s`, which AlphaProof supports. But it runs only on 256-bit-VL machines (Graviton3) and is not reachable on the runner, so we cannot cosim it there. |

**Recommendation: SVE128 (`0x33dc3b0`, 0x5c4 bytes) as the flagship.**
- It is what the GitHub runner, Graviton4 and Grace actually execute by default. That makes the claim
  "the shipped binary on current Arm servers" instead of "with an environment override".
- It needs only one form more than DEFAULT: `FADDA` (single-precision, ordered, predicated). That form
  can be specified exactly from the ASL (`FADDA`: sequential `FPAdd` over active elements, in element
  order). It can be cosimmed on the runner (N2 has SVE), and it is a fold of the scalar `fpAdd`, so the
  bridge lemma reuses the scalar one.
- Both variants need the vector `FADD .4S` extension, which is on the critical path regardless.
- Total ISA extension: 2 forms, well under G3's limit of 15.
- Proof obligations specific to SVE128: VL = 128 (`sve.vlLen = 0`) as a precondition, justified by the
  dispatch rule (SVE128 only when the VL is 128); `whilelo`/`ld1w` predication in the tail loop.

Fallback: DEFAULT (`0x4fc2720`, 0x588 bytes) under `ATEN_CPU_CAPABILITY=default`, if `FADDA` turns out
to be costly. Because the addition order is identical (section 3), the L1 schedule and the T2 error
bound are shared, so switching later costs only the T1 refinement. That makes a nice PDD data point.
Doing DEFAULT first as a stepping stone is also reasonable, since it is the same code minus the SVE
tail.

## 8. Open questions

1. Runner confirmation (`dispatch_probe.py`):
   - capability per env setting;
   - DEFAULT and SVE128 bit-identical;
   - `py_model` matches with 1 thread;
   - FPCR = 0 after import;
   - `sve256` falls back with a warning on N2.
2. The SVE256 identity of order of additions is shown by Python reference and the x86 8-lane build, not
   on a Graviton3. No hardware here has 256-bit SVE.
3. NaN-payload propagation: the binary swaps operands in 7 commutative adds (section 3, corrected). Decide whether
   L1 is bit-exact on NaN payloads (then follow the binary's order) or only up to NaN-ness.
4. The entry contract of `vectorized_inner_sum`:
   - caller guarantees: `size0 >= 4`, contiguous input, `size1 >= 1`, `*out` already holds `+0.0`;
   - with 1-D input and one thread, `serial_for_each` calls the loop once with `size0 = n`,
     `size1 = 1`. This is plausible from the source but not traced through `TensorIteratorBase` here,
     so it is a trusted dispatch fact for TRUSTED.md.
   - n < 4 takes `row_sum` through the scalar path (glue callback, no SIMD).
5. AlphaProof "supported" means only no exception on one state. The semantics of `mov s, v.s[i]`,
   `ld1w`/`whilelo` and the predicated forms still need cosim or ASL review before we rely on them.
6. `libtorch_cpu.so` identity across Python tags (cp311 to cp315) is not checked.
