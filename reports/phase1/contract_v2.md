# Phase 1 corrections, item 5: contract v2 for `torch.sum` (float32, contiguous 1-D, AArch64)

Status: **PROPOSED, not approved.** v2 sits beside v1. v1 (`Kernels/TorchSum/Spec.lean`,
`reports/phase1/contract.md`) is unchanged.

The brief is `tasks/CP1_FIXES.md` item 5. The review items it answers are in
`reports/reviews/2026-12-21-astra-checkpoint1.md` (B4, S2, S3, N3, decisions 1, 4 and 5) and
`reports/reviews/2026-12-21-fable-phase1.md` (§1 minors).

## Files

| File | Role |
|---|---|
| `lean/FPLean/Kernels/TorchSum/SpecV2.lean` | **Frozen statements** (namespace `FPLean.TorchSum.V2`): reference budget, `SumPost`, `TorchSumContractV2`, binary `VisContractV2_SVE128` / `_DEFAULT`. Does **not** import `Schedule.lean`. |
| `lean/FPLean/Kernels/TorchSum/T1V2.lean` | **Versioned** T1 in the v2 shape: `accSum`, `accFlags`, `VisT1V2_SVE128` / `_DEFAULT`. Names the schedule model. |
| `lean/FPLean/Kernels/TorchSum/Proofs/SpecialV2.lean` | FPSR flag lemma for `fpAdd`, quiet-NaN lemma, signed zeros, the sign of `∞` on generic trees. |
| `lean/FPLean/Kernels/TorchSum/Proofs/ContractV2.lean` | Certification of the schedule against the frozen budget, the model contract v2, and v2 ⇒ v1 at model level. |
| `lean/FPLean/Kernels/TorchSum/Proofs/BinaryV2.lean` | Monotonicity of `subroutineOkExt`, T1 ⇒ binary contract v2, and v2 ⇒ v1 at binary level. |
| `lean/FPLean/Kernels/TorchSum/Proofs/RealisableV2.lean` | A satisfiable precondition has `in + 4n ≤ 2^48`, so `n ≤ 2^46`. |
| `lean/FPLean/Kernels/TorchSum/Proofs/WitnessV2.lean` | Non-vacuity witnesses. |

**Import closure of `SpecV2.lean`.** I checked it with `#eval` over `env.header.moduleNames`. Its
`FPLean` modules are only:
- `Trusted.ISAExt`
- `Trusted.Judgment`
- `Bridge.SpecFAdd32`
- `Lemmas.SumTree`
- `Kernels.TorchSum.SpecV2`

`Schedule` is **not** in the closure. The rest of the closure is Mathlib and AlphaProof Code (`Specs.Dsl`, ISA).

## 1. What v2 says

Notation:
- `u = 2^-24`;
- `o` is the initial accumulator. It is `+0` for `torch.sum` and the initial `*out` for the inner binary;
- `s = Σ_{i<n} xᵢ` and `A = Σ_{i<n} |xᵢ|`;
- `D(n) = V2.refDepthD n`.

**Frozen budget (B4).** `refDepthD`, `refCascadeDepth`, `refLvlDepth`, `refLevelPower` and
`refCeilLog2` are defined in `SpecV2.lean` as functions of `n` only. So is Astra's
`refDepthBound = 3·2^lp + ⌊m/2^{3lp}⌋ + 18`. Today they equal v1's `depthD`/`depthBound` by `rfl`
(`refDepthD_eq_depthD`). A schedule change can no longer move the budget. The schedule now has to
certify against it (`ScheduleCertifiesV2 v`):
- its leaves are a permutation of `range n`;
- `(schedule v n).depth ≤ refDepthD n`.

This certificate is a theorem in `Proofs/`, not part of the spec.

**Pointwise post `SumPost o n x r`**, shared by the model level and the binary level:
- **Accuracy, power form (conditional):** `AdmissibleFor D(n) o n x → r finite ∧ |r − (o + s)| ≤ ((1+u)^D(n) − 1)(|o| + A)`.
  - `AdmissibleFor h o n x` means:
    - `o` and all `xᵢ` are finite;
    - `(1+u)^h (|o| + A) < 2^128 − 2^103`.
  - For `o = +0` this is v1's `Admissible`.
- **γ form (conditional corollary):** additionally `D(n)·u < 1 → |r − (o + s)| ≤ γ_{D(n)}(|o| + A)`.
- **Astra form (conditional):** the same with `refDepthBound n`. This form has a **stronger**
  admissibility hypothesis and a looser bound. v1's docstring said "weaker hypothesis"; that was
  wrong (N3).
- **Special values, unconditional (`SpecialPost`):**
  1. If `o` and all `xᵢ` are signed zeros, then `r` is a zero, and `r = +0` when `o = +0`. For
     `torch.sum` this means `+0` for every all-signed-zero input, at any `n`, mixed signs included.
  2. If any of them is a NaN, `r` is a **quiet** NaN.
  3. `r` is never a signalling NaN.
  4. If any of them is `±∞` or NaN, `r` is not finite (as in v1).
  5. If there is a `+∞` and a `−∞`, `r` is a quiet NaN (v1 said only "a NaN").
  6. **Sign of `∞`:** suppose some input is `inf`, every input is finite or equal to `inf`, and the
     finite parts satisfy `(1+u)^D(n)(|fin o| + Σ|fin xᵢ|) < 2^128 − 2^103`. Here `fin a` is `a` if
     `a` is finite, else `+0`. Then `r = inf`.

**Model level (`TorchSumContractV2 f`).** `f 0 x = +0`, and `SumPost (+0) n x (f n x)` holds for every `n`, `x`.

**Binary level (`VisContractWith entryInv stackNeed code`).** The judgment holds for **every** input,
every initial `*out = o`, and every 4-aligned placement whose code ends at or below `2^48`.
Admissibility appears only inside the post. The judgment is the trusted `subroutineOkExt` from
`Trusted/Judgment.lean`:
- every `StepExt` execution terminates and reaches a returned state without fault, halt, exit or OOM;
- `sp` and the AAPCS64 callee-saved registers are preserved;
- the caller frame `R` is preserved;
- the pointer array and the input are unchanged (read-only);
- the frame is given back;
- `*out = r` with `SumPost o n x r`;
- FPSR satisfies `FpsrPost`: `FPSR' = FPSR ||| f` with `f ⊆ IOC|OFC|UFC|IXC` (mask `0x1D`).

There are two instances:
- `VisContractV2_SVE128 code`: `VL128`, 176-byte frame;
- `VisContractV2_DEFAULT code`: no VL requirement, 160-byte frame.

**Versioned T1 (`T1V2.lean`).** `r = accSum .neonWheel o n x = o ⊕ inner` bit for bit, and
`FPSR' = FPSR ||| accFlags`: the OR of the flags of every addition, including the last one. Only
this layer fixes the NaN payload and the exact flags.

## 2. Facts read from the binary

These come from `kernels/torch_sum/wheel/vis_float_{SVE128,DEFAULT}.s`.

- **`*out` is accumulated, not overwritten.** The listings show:
  - SVE128 `0x33dc7c0`–`0x33dc808`: `ldr s3,[x14] … fadd s0, s3, s0; str s0,[x14]`;
  - DEFAULT `0x4fc2afc`–`0x4fc2b48`: `ldr s2,[x16] … fadd s0, s2, s0; str s0,[x16]`.

  The `*out` operand comes first, as `Variant.neonWheel` already models (`wheel_recon.md` §3). So v2
  generalises v1's `*out = +0` precondition to any `o`, and specifies `o + Σxᵢ` (Fable minor).
- **`x4`:** `cmp x4,#0; b.gt` is a signed test at entry. `cmp x16, x4; b.ne` after the store ends the
  row loop. With `x4 = 1`, exactly one row is summed.
- **`x1`, `x2`:** these are added to row pointers only after the row's loads and store:
  - SVE128: `add x9,x9,x1`, `add x8,x8,x1`, `add x14,x14,x2`;
  - DEFAULT: `add x7/x10/x11, …, x1`, `add x16,x16,x2`.

  They are never dereferenced when `x4 = 1`, so they stay **unconstrained**. This is the Fable minor
  on stating the x1/x2 bounds.
- **`x3 = n`, signed arithmetic:**
  - `cmp x3,#0; csel; asr` computes `⌊n/32⌋` and `⌊n/4⌋`;
  - `cmp x3, x5` is a signed comparison;
  - byte offsets up to `4n` are formed (`lsl x8,x7,#7`, `lsl x5,x0,#2`).

  `4 ≤ n < 2^61` keeps `n` positive and `4n < 2^63`. One intermediate wraps: `lsr x13, x5, #1`,
  where `x5 = ⌊n/4⌋−2−8⌊n/32⌋` can be −1 or −2. The loop bound built from it (`0x33dc6d4`) is only
  used behind the guard `cmp x15, x19; b.le` (`0x33dc73c`). Showing that `n < 2^61` is enough is a
  Phase 2 proof obligation.
- **Frames:** SVE128 uses `stp x29,x30,[sp,#-0xb0]!` (176 bytes). DEFAULT uses
  `stp x29,x30,[sp,#-0xa0]!` (160 bytes).

## 3. v1 → v2 differences

| # | v1 (`Spec.lean`) | v2 (`SpecV2.lean`) | Why (review item) |
|---|---|---|---|
| 1 | `depthD`/`depthBound` use `levelPower` from `Schedule.lean`; `Admissible` depends on schedule code | `refDepthD`/`refDepthBound` with their whole dependency closure in `SpecV2.lean`; the spec does not import `Schedule.lean` | Astra **B4**; decision 5 ("freeze an independent reference `depthD`") |
| 2 | `ModelContract v` includes `Schedule_Coverage`, `Schedule_Depth` | `TorchSumContractV2 f` is about input/output only. Coverage and depth form the **certificate** `ScheduleCertifiesV2` (`Proofs/ContractV2.lean`) | Astra **B4** ("ModelContract also embeds structural properties of the current schedule") |
| 3 | Model contract over `Variant` (`torchSum v`) | Over any function `f : ℕ → (ℕ → BitVec 32) → BitVec 32`; proved for `torchSum .neonWheel` and `.neon` | B4 (frozen statement independent of the model) |
| 4 | `VisContract`: `Admissible → subroutineOkExt …`; no safety guarantee for NaN, `±∞` or overflow inputs | Judgment holds for **all** inputs. Accuracy sits inside the post as `AdmissibleFor → …` | Astra **S3**; decision 1 |
| 5 | Output word must hold `+0` on entry; result `+0 ⊕ inner` | Any initial `o`; post specifies `o + Σxᵢ` with budget term `|o| + A` | Fable minor (generalise `*out = +0`); the binary accumulates (§2) |
| 6 | One shape with `VL128` for both binaries, frame 176 | `VisContractWith entryInv stackNeed`; SVE128: `VL128`, 176; DEFAULT: no VL, 160 | Fable minor; Astra decision 4 ("give DEFAULT its own judgment without VL") |
| 7 | FPSR: `∃ f, FPSR' = FPSR ||| f` (any bit) | `f &&& ~~~(IOC|OFC|UFC|IXC) = 0` | Astra **S3** (unrelated bits could be set); verified against vendor `fpAdd` (§4) |
| 8 | Special: NaN in ⇒ NaN out | NaN in ⇒ **quiet** NaN out; and `r` is never a signalling NaN | Astra **S3** (an sNaN output satisfied v1) |
| 9 | `n = 0 ⇒ +0`; nonempty all-zero input could return `−0` | All-signed-zero input ⇒ `+0` for every `n` (`o = +0`); for general `o`: zero, and `+0` if `o = +0` | Astra **S3** |
| 10 | `[+∞,0,0,0]` could return `−∞` | Clause 6: sign of `∞` under "no NaN, one infinity sign, finite parts do not overflow" (sufficient condition over ℝ) | Astra **S3** |
| 11 | `+∞` and `−∞` ⇒ NaN | ⇒ quiet NaN | S3 (strengthening) |
| 12 | Accuracy only at `o = +0` | Accuracy for general `o`: `|r − (o+s)| ≤ ((1+u)^D − 1)(|o| + A)`. Same `D(n)`, because `D` already counts the final `*out` addition | #5 |
| 13 | `TorchSum_AccuracyAstra` docstring: "weaker hypothesis" | Documented as a stronger hypothesis with a looser bound | Astra **N3** |
| 14 | `n < 2^61`, `inP + 4n ≤ 2^64`, effective domain not stated | Same formal bounds, justified from the signed arithmetic (§2). **Proved:** a satisfiable precondition has `inP + 4n ≤ 2^48`, so `n ≤ 2^46` (`RealisableV2.lean`) | Astra **S2** (48-bit realisability); Fable minor (`visMaxN` from the binary) |
| 15 | T1 (`VisT1`): `r = torchSum`, flags of `schedule` | T1V2: `r = o ⊕ inner`, flags `accFlags`. The judgment is the unified `Trusted/Judgment.lean` one, as in v1 after `6583cd1` | Follows #5, #6 |
| 16 | v1 ⇒ ? | **v2 ⇒ v1 proved** at binary level (`visContract_of_visContractV2`). At model level `modelContractV1_of_V2` gives accuracy (three forms) and special values, four of `ModelContract`'s six conjuncts; coverage and depth are in `ScheduleCertifiesV2`, proved separately (row 2) | "Never weaken": v2 is at least as strong as v1 |

Kept unchanged:
- `n ≥ 4` for the inner binary (Astra decision 1: "keep n ≥ 4");
- `x4 = 1`;
- the read-only pointer array and input;
- the `stackFrame` assertion;
- `VisCodeAt`, which is copied into `V2` together with `xsFun` and `floatBytes`;
- the accuracy form;
- the γ corollary.

## 4. What is proved and what is only stated

All theorems below build, with axioms `{propext, Classical.choice, Quot.sound}` only.
`fpAdd_flags_just` uses only `{propext, Quot.sound}`. The output of `#print axioms` is in
`.lake/work/cp1_contract/audit.log`. There is no `sorry`, `native_decide`, `bv_decide`, `axiom` or
`extern`, and `ci/lint.sh` passes.

**Certification and budget (`Proofs/ContractV2.lean`)**
- `refDepthD_eq_depthD n : V2.refDepthD n = depthD n` (`rfl`).
- `refDepthD_le_refDepthBound`.
- `scheduleCertifiesV2_neonWheel : ScheduleCertifiesV2 .neonWheel`:
  - `∀ n, (schedule .neonWheel n).leaves ~ range n`;
  - `∀ n, (schedule .neonWheel n).depth ≤ V2.refDepthD n`.

**Model contract v2**
- `torchSumContractV2_neonWheel : V2.TorchSumContractV2 (torchSum .neonWheel)`, and the same for `.neon`.
- `accSum_sumPost (v) (hv) (hn : n ≠ 0) o x : V2.SumPost o n x (accSum v o n x)`. This covers one
  call with **any** initial `o` and any `n ≥ 1`.

  Proof route:
  - the call is the tree `add (leaf n) inner` over `x 0 … x (n−1), o`;
  - its leaves are a permutation of `range (n+1)`;
  - its depth equals the schedule's, `≤ depthD n`;
  - the generic T2 bound (through `depthNZ`) finishes the accuracy part;
  - the special values come from the bridge's bit-level `fadd32` cases.
- `modelContractV1_of_V2 v : V2.TorchSumContractV2 (torchSum v) → TorchSum_Accuracy v ∧ TorchSum_AccuracyGamma v ∧ TorchSum_AccuracyAstra v ∧ TorchSum_Special v`.

**Supporting lemmas (`Proofs/SpecialV2.lean`)**
- **`fpAdd_flags_just fmt a b`:** `(fpAdd fmt .RNE a b).2 &&& ~~~fpsrExcMask = 0` for every format.
  It is read off the vendor definition:
  - `processNaNs2` returns `IOC` or `0`;
  - `∞−∞` returns `IOC`;
  - `roundDyadic` returns `0`, `OFC|IXC`, or `UFC?|IXC?`.

  So FADD never sets DZC or IDC. With `FZ = 0` the vendor never produces IDC, and DZC appears only in
  `fpDiv`. From it:
  - `SumTree.flags_just`;
  - `accFlags_just`.
- **`fadd32_isQNaN_of_isNaN`:** every NaN that `fadd32` produces is quiet.
- **`eval_isZero`:** a tree over signed zeros evaluates to a signed zero.
- **`GenericInf.eval_inf_sign`:** the sign of `∞` on any generic tree with no overflow in the finite parts.

**Binary level (`Proofs/BinaryV2.lean`)**
These are statement-level facts. Nothing here executes the binary.
- `subroutineOkExt_mono`: the trusted judgment is monotone.
- **`visContractV2_of_visT1V2 : VisT1V2With ei sn code → V2.VisContractWith ei sn code`**, and its
  instances `…_SVE128_of_visT1V2` and `…_DEFAULT_of_visT1V2`. For each binary, Phase 2 therefore
  has to prove **only** the bit-exact T1. The contract v2 then follows from theorems already proved.
  For `n < 4` the precondition is unsatisfiable (`visSpec_vacuous`).
- `visContract_of_visContractV2 code : V2.VisContractV2_SVE128 code → VisContract code` (v1).

**Realisability (`Proofs/RealisableV2.lean`)**
- `visPre_input_below_2pow48`: under `UserVaMapped`, a satisfiable `pre ∗ R` has `inP + 4n ≤ 2^48`.
- `visPre_n_le_2pow46`: under `WellFormedEntry`, `n ≤ 2^46`.

**Witnesses (`Proofs/WitnessV2.lean`)**
- `infClause_nonvacuous`: Astra's `[+∞, +0, +0, +0]` meets every premise of clause 6, and the model returns `+∞`.
- `negZeros_eval`: `[−0,−0,−0,−0] ↦ +0`.
- `sNaN_eval`: `[0x7F800001, 0, 0, 0] ↦ 0x7FC00001`, which is quiet.
- `accuracyV2_nonvacuous_554`: the v1 witness at `n = 554` is v2-admissible, has nonzero error, and lies within the frozen budget.

These use `decide +kernel` on `n = 4` trees.

**Stated only, Phase 2+.** The following are unproved:
- `VisT1V2_SVE128 code`;
- `VisT1V2_DEFAULT code`;
- hence `VisContractV2_SVE128` and `VisContractV2_DEFAULT` for the real wheel bytes.

`code` is still a free parameter. Pinning the wheel bytes with a sha chain is a Phase 2 item (Fable).
These are not formalised either:
- that `n < 2^61` is enough for the binary's index arithmetic (§2);
- the strict bound `n < 2^46`. It needs disjointness of the output word; only `n ≤ 2^46` is proved.

## 5. Open questions for the owner

1. **`depthD` or `depthNZ` for the frozen budget.** v2 freezes the reference `refDepthD`. It counts
   the `+0` starts and the `*out` addition, as v1 does. Astra recommends freezing an independent
   `depthD` and using `depthNZ` internally, and the proofs already go through `depthNZ ≤ depth ≤ D`.

   A tighter frozen budget is possible. It would be a closed form for `depthNZ`, for example
   D(4) = 3 instead of 15, and 6 lower at large `n`. That needs a new closed form and a new
   certificate (`depthNZ ≤ budget`), and neither is written. **Recommendation:** freeze `refDepthD`
   as in v2 now. Add a `depthNZ`-based budget later only as a strictly stronger v3.
2. **The `∞` sign condition** (clause 6) is a sufficient condition. It requires the finite parts,
   with infinities replaced by `+0`, to satisfy the power-form no-overflow test with `D(n)`. Inputs
   such as `[+∞, maxFinite, maxFinite, …]` can still return `+∞`, but v2 does not promise it.
   Approve the condition, or ask for a sharper one, for example one stated per subtree.
3. **FPSR.** v2 says only "only `IOC|OFC|UFC|IXC` may be set; nothing is cleared". Stronger
   contract-level facts are possible but not stated. One example: admissible inputs never set `IOC`
   or `OFC`. Should they be added?
4. **General `o`.** v2 specifies the binary for any initial `*out`. `torch.sum` itself always passes
   `+0` (`fill_(0)`). Keep the generalisation: it costs nothing in the proofs, and it makes the
   binary contract independent of a trusted dispatch fact. Or restrict to `o = +0` as in v1.
5. **Signed zeros with `o = −0`.** For all-zero inputs the model returns `+0` even when `o = −0`,
   because every accumulator starts from `+0`. v2 promises only "a zero" in that case. Strengthening
   it needs a zero-rootedness lemma for the whole schedule, which is not written.
6. **Effective domain.** The formal bound stays at `n < 2^61`, which comes from the signed
   arithmetic. The realisable domain is `n < 2^46`, and `n ≤ 2^46` is proved. Should the
   precondition state `inP + 4n ≤ 2^48` directly? It is equivalent for satisfiable calls.
7. **Root imports.** I did not edit `lean/FPLean.lean`. These lines should be added there, since the
   audit checks that every module is imported:
   ```
   import FPLean.Kernels.TorchSum.SpecV2
   import FPLean.Kernels.TorchSum.T1V2
   import FPLean.Kernels.TorchSum.Proofs.SpecialV2
   import FPLean.Kernels.TorchSum.Proofs.ContractV2
   import FPLean.Kernels.TorchSum.Proofs.BinaryV2
   import FPLean.Kernels.TorchSum.Proofs.RealisableV2
   import FPLean.Kernels.TorchSum.Proofs.WitnessV2
   ```

## 6. Build and cost

- **Build:** `lake build` of the 7 new modules succeeds (log: `.lake/work/cp1_contract/build_all.log`).
  The incremental build took about 21 s wall.
- **Agent wall-clock:** about 0.5 h.
- **Proof iterations:** about 30 `lake env lean` runs. The ones that needed real work were:
  - the `fpAdd` flag lemma, which took about 7 attempts to find a tactic shape that does not blow up on `roundDyadic`;
  - the quiet-NaN lemma, which hit a `2^128 : ℝ` recursion-depth issue, avoided by case-splitting on finiteness instead;
  - the unifier hints in `BinaryV2`.
