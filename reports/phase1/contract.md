# Phase 1, item 5: proposed contract for `torch.sum` (float32, contiguous 1-D, AArch64)

Status: **PROPOSED, not approved.** This needs owner approval at Checkpoint 1.

The Lean statements are in `lean/FPLean/Kernels/TorchSum/Spec.lean`. The proofs of part (a) are in `lean/FPLean/Kernels/TorchSum/Proofs/`: `Depth.lean`, `Coverage.lean`, `Special.lean`, `Contract.lean` and `Witness.lean`.

## 1. Scope

- **Target:** `torch.sum(x)` where `x` is a contiguous 1-D float32 tensor of length `n`, reduced to one value. The binary is the torch 2.16.0 aarch64 wheel (`git_version 3136e671…`).
- **Threads:** one thread (`set_num_threads(1)`, or `n < 32768`). In that case `serial_for_each` calls `loop(data, strides, n, 1)` exactly once. This is a trusted dispatch fact.
- **Capability:**
  - SVE128 with VL = 128. This is formal in (b) as `VL128 s0 := s0.sve.vlLen = 0`.
  - DEFAULT, under `ATEN_CPU_CAPABILITY=default`.
  - Both run `vectorized_inner_sum<float>` with 4 lanes, `ilp_factor = 8`, `tail_ilp_factor = 2`.
  - Both use the operand order `Variant.neonWheel`, which matched both wheel binaries bit for bit on the hardware run.
- **Small inputs:** for `n < 4` torch uses `row_sum` in the glue callback. Part (a) covers this case; part (b) does not.
- **FPCR = 0** (RNE, FZ = 0, DN = 0). Every addition is AlphaProof's `fpAdd fpFormat32 .RNE`. AlphaProof's state has no FPCR field.
- **Output pre-fill:** torch fills the output with `+0.0f` first. For `n = 0` the result is `+0.0f`.
- **Trusted, not proved:** `TensorIterator` dispatch and the Python/C++ call path.

## 2. The contract in prose

Notation:
- `u = 2^-24`;
- `s = Σ_{i<n} toReal32 xᵢ` is the real sum;
- `A = Σ_{i<n} |toReal32 xᵢ|`;
- `ŝ` is the float32 result.

**Accuracy budget.** `D(n) = depthD n` is a closed form taken from the L1 model's structure:

- `D(0) = 0`.
- `D(n) = n + 7` for `1 ≤ n < 4`.
- For `n ≥ 4`, let:
  - `m = ⌊n/32⌋`;
  - `lp = levelPower m = max 4 (CeilLog2 m / 4)`, the source's `level_power`, matched exactly with `utils::CeilLog2`;
  - `S = 2^lp`;
  - `b = ⌊m/S⌋` and `q = m mod S`;
  - `b₁ = b mod S`, `b₂ = ⌊b/S⌋ mod S`, `b₃ = ⌊b/S²⌋ = ⌊m/S³⌋`;
  - `dⱼ = 0` if `bⱼ = 0`, else `j·S + bⱼ`;
  - `cascade = max(max(max(q, d₁)+1, d₂)+1, d₃)+1`;
  - `t = ⌊(⌊n/4⌋ − 8m)/2⌋` (0 to 3 vector-tail steps) and `s' = n − 4(8m + 2t)` (0 to 7 scalar-tail elements).

  Then `D(n) = max(s', cascade + t + 3) + 9`. The `+9` is 3 fold additions, 8 horizontal additions and 1 store.

`depthBound n = 3S + ⌊m/S³⌋ + 18` is Astra's bound. It is proved that `D(n) ≤ depthBound n` (`depthD_le_depthBound`).

**Admissible inputs** (`Admissible n x`):
- every `xᵢ` with `i < n` is finite;
- `(1+u)^D(n) · A < 2^128 − 2^103`.

No bound on `n` is needed at the model level.

**Guarantees.** These hold for `Variant.neonWheel` and also for `Variant.neon`:
- **Accuracy** (`TorchSum_Accuracy`): `ŝ` is finite and `|ŝ − s| ≤ ((1+u)^D(n) − 1)·A`.
- **γ form** (`TorchSum_AccuracyGamma`): if `D(n)·u < 1`, then `|ŝ − s| ≤ γ_{D(n)}·A`.
- **Astra corollary** (`TorchSum_AccuracyAstra`): the same with `depthBound`.
- **Coverage** (`Schedule_Coverage`): the schedule's leaves are a permutation of `0..n-1`.
- **Depth** (`Schedule_Depth`): `depth ≤ D(n)`.
- **Special values** (`TorchSum_Special`), checked against what the model does:
  - `n = 0` gives `+0.0f`;
  - any NaN input gives a NaN;
  - any non-finite input gives a non-finite result;
  - a `+∞` input together with a `-∞` input gives a NaN.

  The NaN payload is not part of the contract. Overflow of finite inputs is excluded by admissibility.

**Binary-level shape** (part (b), Phase 2+). It is stated only in trusted vocabulary:
- `Specs.Dsl` separation logic;
- `subroutineOkExt`, which is `Specs.Dsl.subroutine_ok_with .sysv Program.pureMem … WellFormedEntry` definition for definition, but with `FPLean.Trusted.StepReachesExt` in place of `StepReaches`, plus an entry invariant;
- `VL128`.

The spec `visSpec` describes `vectorized_inner_sum(data, outer_stride, out_stride, size0, size1)`:
- **Entry registers:** `x0 = dataP`, `x3 = n`, `x4 = 1`. `x1` (outer stride) and `x2` (out stride) are unconstrained, because they are unused or only multiplied by `j = 0`.
- **Size and addresses:** `4 ≤ n < 2^61`, and `inP + 4n ≤ 2^64`.
- **Memory footprint:**
  - the 16-byte pointer array `[outP, inP]` is read-only (`pointsToBytesRO`);
  - the `4n` input bytes are read-only;
  - the 4-byte output word holds `+0.0f` on entry and is read-write;
  - `stackFrame s0 176` covers the 176 bytes below `sp` (SVE128 `stp x29, x30, [sp,#-0xb0]!`; DEFAULT needs 160).

  The same resources are returned. The output word then holds `r`.
- **`VisT1 code`:** `r = torchSum .neonWheel n x`, bit-exact. FPSR policy: `FPSR' = FPSR ||| flags`, where `flags` is the OR of the exception flags of every addition in the schedule (`SumTree.flags`).
- **`VisContract code`:**
  - **Pre:** the input is admissible.
  - **Post:** `r` is finite and within the accuracy budget, and FPSR flags are only set (`∃ f, FPSR' = FPSR ||| f`).
  - **From `subroutineOkExt`:** termination, no fault, callee-saved registers and `sp` preserved, and the caller frame `R` preserved.

  Proof plan: `VisT1` plus `TorchSum_Accuracy .neonWheel`.

## 3. Depth bound vs exact depth

`depthD` equals the model's `(schedule .neonWheel n).depth`:
- for every `n ≤ 5000` (`#eval`);
- at 423 sampled `n` up to 16 777 248 (compiled `torchsum_model --depth`);
- at the running-maximum points of `reports/phase0/l1_model.md` §3.

The theorem proves only `depth ≤ depthD`.

| n | m | exact depth = `depthD` | `depthNZ` | Astra `depthBound` |
|---|---|---|---|---|
| 1 | 0 | 8 | 0 | 66 |
| 3 | 0 | 10 | 2 | 66 |
| 4 | 0 | 15 | 3 | 66 |
| 24 | 0 | 18 | 9 | 66 |
| 40 | 1 | 17 | 11 | 66 |
| 511 | 15 | 33 | 28 | 66 |
| 554 | 17 | 33 | 28 | 66 |
| 8223 | 256 | 50 | 44 | 66 |
| 122911 | 3840 | 64 | 58 | 66 |
| 131103 | 4096 | 65 | 59 | 67 |
| 917535 | 28672 | 71 | 65 | 73 |
| 4063263 | 126976 | 95 | 89 | 97 |
| 16777247 | 524288 | 192 | 186 | 194 |
| 16777248 | 524289 | 125 | 119 | 130 |
| 268435487 | 8388608 | 368 | – | 370 |
| 2139095071 | 66846720 | 463 | – | 465 |

For the 268M and 2.1G rows, the exact column is `depthD` evaluated (the l1_model formula); the model trees were not built at those sizes.

Astra's bound is 2 above the worst case at large `m`, and loose for small `m` (66 against 8–64). `depthNZ` is 6 below `depth` for large `n` and much smaller for small `n`. The generic T2 bound accepts `depthNZ`, but the contract uses `depth` (see §5).

## 4. What is proved

All of the following build, with axioms {propext, Classical.choice, Quot.sound}:
- for all `n`, not a range;
- for every `Variant.IsNeonFamily` variant;
- with `ModelContract .neonWheel` and `ModelContract .neon` as the top theorems.

Build cost: about 10 s wall for the 6 modules, peak RSS 4.3 GB (the lake process including imports).

**`Proofs/Depth.lean`**
- `schedule_depth_le_depthD`: `(schedule v n).depth ≤ depthD n`. The cascade invariant uses exact level depths. The bit-mask promotion test is converted to div/mod by `and_mask_shift`.
- `cascadeDepth_le`, `depthD_le_depthBound` and `schedule_depth_le`: the Astra form.

**`Proofs/Coverage.lean`**
- `schedule_coverage`: leaves `~` `range n`.
- The proof works over multisets: `multiRowSum_spec`, `vecTail_spec`, `foldAcc_spec` (`take 8` after the fold holds all 32 columns) and `msT_vecInnerSum`.

**`Proofs/Special.lean`**
- Bit facts: `isNaN32_quiet` and `inf_eq_of_sign`.
- Per-addition lemmas: `fadd32_nan_left/right`, `fadd32_nonfinite`, `fadd32_infOrNaN_left/right` and `fadd32_pos_neg`.
- Tree lemmas: `eval_nan`, `eval_nonfinite` and `eval_pos_neg`.

**`Proofs/Contract.lean`**
- `torchSum_accuracy_for`: any budget `h ≥ depthD n`, through `SumTree.ofTorch` and the generic T2.
- `torchSum_accuracy`, `torchSum_accuracyGamma`, `torchSum_accuracyAstra` and `torchSum_special`.
- `modelContract_neonWheel_holds` and `modelContract_neon_holds`.

**`Proofs/Witness.lean`** uses input `x₀ = 1`, `xᵢ = 2^-24(1+2^-23)`.
- **`modelContract_nonvacuous_554`:**
  - At `n = 554` there are 17 cascade rows: one full block of 16 promoted to level 1, plus 1 leftover row, a vector-tail step and a 2-element scalar tail.
  - The input is admissible.
  - The result `1 + 290·2^-23` (computed by `decide +kernel` from the bits, about 1 s) is finite and differs from `s`.
  - The error is larger than the **depth-26** budget `((1+u)^26 − 1)·A`, so the depth term is essential.
  - The `D(554) = 33` bound holds.
- **`modelContract_nonvacuous_4`:** the smallest vector-path input; the error is nonzero.
- **Structural facts:** `w554_depth = 33`, `w554_depthD = 33`, `w554_depthBound = 66` and `w554_rows`.

## 5. Open items and notes

1. **Part (b)** is a statement shape only. `VisT1` and `VisContract` are parametric in the code bytes. Phase 2 must:
   - pin the SVE128 bytes;
   - confirm the `n < 2^61` index limit and the 176-byte stack against the binary;
   - prove `VisT1` over `StepReachesExt`.

   The FPSR policy is my proposal, and the owner should decide it. The proposed form: T1 gives the exact OR over additions; the contract says only that flags are set, never cleared. It assumes the binary performs exactly the model's additions, including the `+0` additions. The compiler cannot drop those without changing `-0` results.
2. **`subroutineOkExt`** is a new definition in `Spec.lean`. It copies `subroutine_ok_with` with `StepReachesExt`. It could move to `Trusted/` if it is preferred there.
3. **The contract uses `depth`, not `depthNZ`.** A `depthNZ` closed form (6 lower at large `n`, much lower for `n < 32`) would make admissibility slightly weaker and the bound slightly tighter. It is not derived or proved.
4. **Only `depth ≤ depthD` is proved; equality is measured.** Equality is not needed for soundness.
5. **Lean quirk.** Projecting a hypothesis whose type mentions `ovfThreshold32` (e.g. `hadm.2`) hits `maximum recursion depth`. `Proofs/Contract.lean` uses `attribute [local irreducible] ovfThreshold32` to avoid it. The same may affect other users of `Lemmas/SumTree.lean`.
6. **Root imports.** The new modules are not imported by `lean/FPLean.lean`, which I was told not to edit. Proposed additions:
   - `FPLean.Kernels.TorchSum.Spec`
   - `FPLean.Kernels.TorchSum.Proofs.{Depth,Coverage,Special,Contract,Witness}`
7. **`Schedule.lean`** is not changed by me. The `-- STATUS` header was missing; the orchestrator is adding it.
