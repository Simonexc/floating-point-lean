# Phase 0.5: schedule model (L1) of `torch.sum`, and its conformance test

Status: model written and checked locally (see §6); **hardware conformance run pending**.

Target: torch 2.16.0+cpu aarch64 wheel, `torch.version.git_version = 3136e671b6655d0fc6b0ac390914ce030fdb473c`.
Sources were fetched at that commit into `.lake/work/l1/src/` (not committed). Line citations:
`SK` = `aten/src/ATen/native/cpu/SumKernel.cpp`, `TIR` = `aten/src/ATen/native/TensorIteratorReduce.cpp`,
`TII` = `aten/src/ATen/TensorIteratorInternal.h`, `TI` = `aten/src/ATen/TensorIterator.cpp`,
`RO` = `aten/src/ATen/native/ReduceOps.cpp`, `VB` = `aten/src/ATen/cpu/vec/vec_base.h`,
`DS` = `aten/src/ATen/native/DispatchStub.{h,cpp}`, `U` = `aten/src/ATen/native/cpu/utils.h`.

Files:
- `lean/FPLean/Kernels/TorchSum/Schedule.lean`: the model (`FPLean.TorchSum.schedule`, `SumTree`,
  `eval`, `depth`, `depthNZ`, `numAdds`, `leaves`; variants `neon`, `neonWheel`, `sve256`, `avx2`).
- `tests/conformance/TorchSumModel.lean`: exe `torchsum_model` (one `[[lean_exe]]` stanza in
  `lakefile.toml`).
- `tests/conformance/gen_sum_cases.py`: deterministic case generator (splitmix64, pure Python).
- `tests/conformance/run_torch_sum.py`: torch side. `tests/conformance/compare_sum.py`: comparison.
- `tests/conformance/src_harness/`: compiles the *source text* of `SumKernel.cpp`'s float path on any
  host (a check of the model against the source, not against the wheel).
- `ci/arm/torch_sum_conformance.sh`: the ARM runner part.

## 1. What `torch.sum(x)` executes (contiguous 1-D float32, one thread)

1. `sum` → structured `sum_out` (`RO:1304-1327`). If `iter.numel() == 0`: `result.zero_()` (+0).
   `should_use_acc_buffer` is false for float (`RO:1284-1290`). Otherwise `sum_stub` →
   `sum_kernel_impl` (`SK:721-736`) → `cascade_sum<IdentityMap, float>` (`SK:602`).
2. `is_identity`, so the all-reduce branch at `SK:678-706` is skipped. `iter.output_base().fill_(0)`
   (`SK:707`, +0) then `iter.parallel_reduce(loop)` (`SK:708`).
3. `parallel_reduce` (`TIR:24-37`): with `get_num_threads() == 1` (or `numel < GRAIN_SIZE = 32768`)
   it calls `serial_for_each(loop, {0, numel})`. With more threads and n ≥ 32768 it uses
   `two_pass_reduction` (different order; out of scope).
4. `serial_for_each` (`TI:763-778`, `TII:39-57`): a 1-D (or 0-D) iterator takes the `ndim <= 1`
   branch and makes **exactly one call** `loop(base_ptrs, strides, n, 1)`. There is no chunking.
   `get_strides` pads to 2-D with zero strides (`TI:45-56`), so `strides = {0, 4, 0, 0}`
   (out, in for dim 0; out, in for dim 1).
5. `loop` (`SK:606-676`): `in_strides = {4, 0}`, `out_strides = {0, 0}`; no swap (`SK:613`), not the
   "not a true reduction" case (`SK:620`).
   - `n >= Vectorized<float>::size()` (4): `vectorized_inner_sum` (`SK:653-660`).
   - `n < 4`: `in_strides[0] < in_strides[1]` is `4 < 0`, false, so `scalar_outer_sum` (`SK:672-674`),
     which for `size1 = 1` is one `row_sum<float>` call (`SK:589-594`). (`scalar_inner_sum` would also
     be one `row_sum` call.)
6. Types: `acc_t = acc_type<float, true> = float`, `vec_t = vacc_t = Vectorized<float>`, so the vector
   load is a plain `loadu` (`SK:111-114` → `SK:54-64`) and the scalar load is a plain load
   (`SK:83-86`). Output store is `*ptr += value` (`SK:309-315`).
7. Variant constants: on aarch64 without `CPU_CAPABILITY_SVE256`, `VECTOR_WIDTH = 16` (`VB:71-82`),
   so `Vectorized<float>` is the NEON 4-lane class (`vec128.h:7-11`) **for both DEFAULT and SVE128**
   (the SVE128 build only changes compiler flags, `cmake/Codegen.cmake:440-446`), and
   `ilp_factor = 8`, `tail_ilp_factor = 2` (`SK:473-479`). SVE256 has 8 lanes, 4, 1.
   On x86, the AVX512 build registers `nullptr` for `sum_stub` (`DS.h:499-504`), so AVX512 machines run
   the AVX2 kernel (8 lanes, 4, 1); DEFAULT on x86 also has 8 lanes (`VECTOR_WIDTH = 32`).

## 2. The order of additions (variant `neon`: L = 4 lanes, I = 8, T = 2)

Notation: `x_i` input, `⊕` binary32 RNE addition, `0` is +0.0f. All "zeros" below are +0.0f.

**n = 0:** result `+0`.

**1 ≤ n < 4 (`row_sum`, `SK:441-460`):** `multi_row_sum<float,4>` on 0 rows returns four
`((0⊕0)⊕0)⊕0` values (`SK:430-437`); then `p0 = (…((p0 ⊕ x_0) ⊕ x_1) …) ⊕ x_{n-1}` (`SK:451-453`),
`p0 = ((p0 ⊕ p1) ⊕ p2) ⊕ p3` (`SK:455-457`), result `0 ⊕ p0` (`SK:313`).

**n ≥ 4 (`vectorized_inner_sum`, `SK:462-517`):** `vec_size = ⌊n/4⌋`, `m = size_ilp = ⌊vec_size/8⌋ = ⌊n/32⌋`.
Think of 32 independent scalar columns `c = 4k + l` (vector accumulator `k`, lane `l`); row `r`, column
`c` is `x_{32r+c}`.

1. *Cascade* `multi_row_sum<Vectorized<float>, 8>` on `m` rows (`SK:374-439`):
   `lp = max(4, ⌊CeilLog2(m)/4⌋)` with `CeilLog2(x) = 1` for `x ≤ 2`, else `bit_width(x-1)` (`U:137-143`);
   `S = 2^lp`. Four levels `a0..a3` per column, all `+0`.
   For each full block `β = 0, 1, …, ⌊m/S⌋-1` (`SK:393-418`):
   `a0 ⊕= x` for the S rows of the block in order (`SK:394-402`); then with `i = (β+1)·S`:
   `a1 = a1 ⊕ a0, a0 = 0`; stop if `i & ((S-1) << lp) ≠ 0`; `a2 = a2 ⊕ a1, a1 = 0`; stop if
   `i & ((S-1) << 2lp) ≠ 0`; `a3 = a3 ⊕ a2, a2 = 0` (`SK:404-417`). Equivalently, with `b = β+1`:
   level 1 is promoted when `S | b`, level 2 when `S² | b`.
   Leftover `q = m mod S` rows go into `a0` (`SK:420-428`). Result per column:
   `((a0 ⊕ a1) ⊕ a2) ⊕ a3` (`SK:430-437`).
2. *Vector tail* (`SK:491-496`): `t = ⌊(vec_size − 8m)/2⌋ ∈ {0..3}` steps; step `j` adds vectors
   `8m+2j` and `8m+2j+1` to accumulators 0 and 1: `ps[c] ⊕= x_{32m+8j+c}` for `c < 8`.
3. *Fold* (`SK:498-502`): for `k = 2, 4, 6`: `ps[0] ⊕= ps[k]`, `ps[1] ⊕= ps[k+1]` (lane-wise).
4. *Scalar tail* (`SK:504-507`): `f = 0`, then `f ⊕= x_i` for `i = 4(8m + 2t), …, n−1` (0 to 7 elements).
5. *Horizontal* (`SK:509-515`): `f ⊕= ps[0][0], ps[0][1], ps[0][2], ps[0][3], ps[1][0], …, ps[1][3]`.
6. *Store* (`SK:313`, output pre-filled with +0 at `SK:707`): result `0 ⊕ f`.

Lean: `multiRowSum`, `promote`, `blocks`, `vecTail`, `foldAcc`, `vecInnerSum`, `rowSum`, `schedule`.
The model is a `SumTree` (`zero | leaf i | add l r`); `eval` uses `fpAdd fpFormat32 .RNE`.
`torchsum_model --check` verifies that every schedule reads each position exactly once.

SVE256 (`⟨8, 4, 1⟩`) gives the same order as NEON for n ≥ 8 (same 32-column rows, same tail
columns, same fold pairs, same horizontal order); it differs for 4 ≤ n < 8 (scalar path). The
GitHub runner does not select SVE256.

**Operand order.** Only NaN payloads depend on it (ARM: the first signalling NaN operand wins, else
the first quiet NaN operand). I read `kernels/torch_sum/wheel/vis_float_{DEFAULT,SVE128}.s`:
the cascade, level promotion, remainder rows, level merge, vector tail and the store
(`fadd s0, s3, s0` with `s3 = *out`: `*out` is the first operand, i.e. source order) are in source
order. Commuted are: `ps[1] += ps[3]` (`fadd v3.4s, v5.4s, v3.4s`, DEFAULT `0x4fc2ac0`, SVE128
`0x33dc76c`), and `f += lane` for lanes 1, 2, 3 of both accumulators (`fadd s1, s8, s1`, …, DEFAULT
`0x4fc2b20–0x4fc2b40`, SVE128 `0x33dc7e0–0x33dc800`); lane 0 of each is in source order. The SVE128
scalar tail is `FADDA` (strictly ordered, accumulator first). The scalar `row_sum` path (glue
function) is in source order. (This corrects `wheel_recon.md` §3, which lists `*out += acc` as
swapped and only one horizontal swap.) `Variant.neonWheel` encodes these commutations; the
conformance decides between `neonWheel` and `neon` on NaN cases.

## 3. Depth

`depth` counts every addition on the longest leaf-to-root path; `depthNZ` skips additions whose other
operand reads no input (exact `+0` additions, e.g. into freshly zeroed levels). From the model's
structure (all 32 columns of the cascade have equal depth), for `n ≥ 4`, with `m, lp, S, q` as above,
`b = ⌊m/S⌋`, `b1 = b mod S`, `b2 = ⌊b/S⌋ mod S`, `b3 = ⌊b/S²⌋ = ⌊m/S³⌋`:

    d1 = b1 > 0 ? S + b1 : 0;   d2 = b2 > 0 ? 2S + b2 : 0;   d3 = b3 > 0 ? 3S + b3 : 0
    t3 = max(max(max(q, d1) + 1, d2) + 1, d3) + 1            (cascade output)
    t  = ⌊(⌊n/4⌋ − 8m)/2⌋,  s = n − 4(8m + 2t)               (vector-tail steps, scalar-tail length)
    D(n) = max(s, t3 + t + 3) + 9                            (+3 fold, +8 horizontal, +1 store)

and `D(n) = n + 7` for `1 ≤ n < 4`. This formula equals `(schedule .neon n).depth` for every
`n ≤ 3000` and for 60 larger `n` up to 33 554 463 (checked by `torchsum_model --depth`; script
`.lake/work/l1/depth/formula.py`). Consequences: `D(n) ≤ 3S + ⌊m/S³⌋ + 16` always, so **Astra's
`3B + ⌊m/B³⌋ + 18` is a valid upper bound** (within 2 of the running maxima; loose for
small `m` where the levels are not full: for `m < 4096` it gives 66, against D(4) = 15). Used as an
accuracy budget it would also impose a *stronger* admissibility hypothesis than `depthD` (corrected
2026-12-21: this sentence used to say "slack 2"). Fable's `11·m^¼ + 15` is
above the true maximum for `m ≥ 1` (e.g. 311 vs 192 at `m = 2^19`) but below it for `n < 32` (15 vs 18).
For large `n`, `depthNZ = depth − 6`.

Running maximum of the exact depth over all `n ≤ N` (from the formula):

| N | max D | at n | m = ⌊n/32⌋ | Astra(m) | Fable(m) | depthNZ at that n |
|---|---|---|---|---|---|---|
| 2^5 | 18 | 24 | 0 | 66 | 15 | 9 |
| 2^9 | 33 | 511 | 15 | 66 | 37 | 28 |
| 2^10 | 35 | 543 | 16 | 66 | 37 | 29 |
| 2^13 | 49 | 7711 | 240 | 66 | 58 | 43 |
| 2^14 | 50 | 8223 | 256 | 66 | 59 | 44 |
| 2^17 | 64 | 122911 | 3840 | 66 | 102 | 58 |
| 2^18 | 65 | 131103 | 4096 | 67 | 103 | 59 |
| 2^20 | 71 | 917535 | 28672 | 73 | 158 | 65 |
| 2^22 | 95 | 4063263 | 126976 | 97 | 223 | 89 |
| 2^24 | 191 | 16646175 | 520192 | 193 | 310 | 185 |
| 2^25, 2^26 | 192 | 16777247 | 524288 | 194 | 311 | 186 |
| 2^27 | 239 | 133169183 | 4161536 | 241 | 512 | |
| 2^28 | 367 | 267386911 | 8355840 | 369 | 606 | |
| 2^29, 2^30 | 368 | 268435487 | 8388608 | 370 | 607 | |
| 2^31 | 463 | 2139095071 | 66846720 | 465 | 1010 | |

(The table gives running maxima; the depth *at* `n = 2^31` is D(2^31) = 461.)

The depth drops when `level_power` grows: `D(16777247) = 192` (lp 4, 128 level-3 promotions) but
`D(16777248) = 125` (lp 5). Growth is `Θ(n^{1/4})` within each `lp` band, as both reviewers said.

## 4. Conformance design

Cases (`gen_sum_cases.py`, default seed 20261221, ~1.05 M cases, 1.42·10^8 elements, 1.29 GB text,
sha256 `df26e65a24a03535231e010eabe5ad810ffb05c3c86a670d1e5ddef7d0cf4407`, ~2 min to generate on the VM):
- A: every n in 0..200, 2500 cases each; B: every n in 0..64, 8000 more each (all `n mod 32`,
  `n mod 8`, `n < 4`, `n < 32` many times over);
- C: 20000 cases with n in 201..1200, 2000 with n in 1024..32767;
- D: n = T + d for T = 32·{16, 32, 256, 512, 4096, 8192, 12288} (block, level-2, level-3 promotion
  thresholds for lp = 4) and d in a ±65 offset set;
- E: n = 2^24 + 31 (lp 4, maximal level 3) and 2^24 + 32 (lp 5);
- F: fixed cases: Astra's `[2^24, 1, 0, 0, −2^24, 0, 0, 0]`, all −0, all ones, NaN payload order,
  sNaN order, ±inf alternation (inf − inf), position probes.
Value kinds cycle per case: wide exponent range, narrow range, full finite range, raw 32-bit, special
values (±0, subnormals, ±max, ±inf, qNaN/sNaN with payloads), subnormal-heavy, overflow-heavy,
small integers, signed zeros, cancellation mixes, one or two NaNs/infs in finite data, one-hot.

The case file is regenerated on each side from the seed (no 1.3 GB transfer); `cases.sha256`
from the runner must equal the VM's. Torch builds the tensor from the bits without float conversion
(`torch.frombuffer`), runs `torch.sum` under `torch.set_num_threads(1)`, and reads the result bits with
`view(torch.int32)`.

## 5. How to run

ARM runner (from `ci/arm_experiments.sh`, which gets the output dir as `$1`):

    ci/arm/torch_sum_conformance.sh "$1"        # optional: SEED (default 20261221), SCALE (default 1.0)

It writes `$1/torch_sum/{cases.sha256, torch_sum_auto.txt.gz, torch_sum_default.txt.gz, *.sha256,
*.meta, summary.txt}` (auto = no `ATEN_CPU_CAPABILITY`, SVE128 on the runner; default =
`ATEN_CPU_CAPABILITY=default`).

VM side (after `git fetch vm 'refs/heads/ci-results/*:refs/remotes/vm/ci-results/*'`):

    lake build torchsum_model
    python3 tests/conformance/gen_sum_cases.py > cases.txt && sha256sum cases.txt   # compare with cases.sha256
    split -n l/48 -d -a 2 cases.txt p_ && ls p_?? | xargs -P 24 -I{} sh -c \
      '.lake/build/bin/torchsum_model --check --variant neon-wheel < {} > {}.m' && cat p_??.m > model.txt
    git show vm/ci-results/run-<id>-<attempt>:torch_sum/torch_sum_auto.txt.gz > auto.txt.gz
    python3 tests/conformance/compare_sum.py cases.txt model.txt auto.txt.gz     # exit 0 = conformant
    (same for torch_sum_default.txt.gz; repeat with --variant neon to test source operand order)

## 6. Local results (x86 VM)

All on the full default case set (1 045 293 cases):
- **Model vs the compiled source text** (`src_harness`, NEON constants `ilp 8, tail 2, 4 lanes`,
  g++ -O2 on x86): 0 mismatches except where both results are NaN (69 429 NaN-payload-only, expected:
  x86 NaN propagation differs from ARM's).
- **Model `avx2` vs the real x86 torch 2.16.0 wheel** (same commit; AVX512 machine, which runs the
  AVX2 kernel): 0 mismatches except NaN-payload-only (185 382). The x86 DEFAULT capability (8 lanes,
  generic `Vectorized`) also matched on a 6 263-case subset. This checks the cascade, tails and the
  call path (one `loop` call, +0 output, `n < lanes` scalar path, both 16.8 M-element `lp` cases)
  against a real binary, with different constants than the target.
- **NaN semantics under ARM rules:** the source harness cross-compiled with aarch64 g++ and run under
  `qemu-aarch64` agreed with `Variant.neon` bit for bit on 5 915 cases (an earlier 6 401-case set,
  run interrupted at that point), NaN payloads included.
- `neonWheel` and `neon` differ on 123 701 cases (all both-NaN; 14 625 sign only, the rest payload,
  55 413 of them also sign), so the hardware run will decide
  the operand order.
- Cost of the model run: 3 min 14 s wall for both variants with 24 processes (`--check` on), peak RSS
  1.36 GB per process (the 16.8 M-element cases). Torch on x86: 8 s for all cases. Generation: 1 min 51 s.

The ARM hardware run is the real test; it has not run yet.
