# Phase 1 corrections, item 5: contract v2 for `torch.sum` (float32, contiguous 1-D, AArch64)

Status: **PROPOSED, not approved.** v2 sits beside v1. v1's statements (`Kernels/TorchSum/Spec.lean`,
`reports/phase1/contract.md`) are unchanged in meaning. The file itself did change: the
`subroutineOkExt` definition moved to `Trusted/Judgment.lean` (v1 now uses it from there), and one
docstring was narrowed. A further draft, v2.1, sits beside v2 (§7); v2 is unchanged by it.

**Checkpoint 1 (2026-12-22, `reports/decisions/2026-12-22-checkpoint1.md`).** The owner approved the
model-level contract **v2.2** (`TorchSumContractV2_2`, §9) and the frozen budget `refDepthD`; the
binary-level statements (`VisContractV2_*`, `VisContractV2_1_*`, `VisContractV2_2_*`, `VisT1V2_*`) are
**not** approved and stay the Phase 2 target in the v2.2 shape. The approved declarations are listed in
`ci/approved_statements.txt`. The status line above is kept for history. Every binary-level result
carries the standard qualifiers of [`TRUSTED.md`, "Claim qualifiers"](../../TRUSTED.md#claim-qualifiers)
(eventual outcome, not first return; no execution confinement; no proof that an actual `ret` ran).

**Checkpoint 2 (2026-12-22, `reports/decisions/2026-12-22-checkpoint2.md`).** The owner approved the T1
statement `VisT1V2_SVE128`. With the definitions it is stated in terms of, it is now in `T1V2.lean`,
`SpecVisBinary.lean` and `SpecFlags.lean` (APPROVED). `VisT1V2_DEFAULT` (`T1V2Default.lean`) and the
binary contracts are still proposed.

The brief is `tasks/CP1_FIXES.md` item 5. The review items it answers are in
`reports/reviews/2026-12-21-astra-checkpoint1.md` (B4, S2, S3, N3, decisions 1, 4 and 5) and
`reports/reviews/2026-12-21-fable-phase1.md` (§1 minors).

## Files

**Checkpoint 1, part 2.** The mixed statement files were split, declarations moved unchanged (same
names, namespaces and bodies; printed types and values compared before and after, `LOG.md`):
`SpecV2.lean`, `SpecV2_1.lean` and `SpecV2_2.lean` now hold only approved declarations; v2's
`SpecialPost`, `SumPost`, `TorchSumContractV2` and v2.1's `TorchSumContractV2_1` are in
`SpecV2Superseded.lean` (SUPERSEDED by v2.2); the binary-level parts are in `SpecV2Binary.lean`,
`SpecV2_1Binary.lean` and `SpecV2_2Binary.lean` (PROPOSED); `astraX` is in `SpecV2_2Examples.lean`
(EVIDENCE). The table below names the files as they were before the split.

| File | Role |
|---|---|
| `lean/FPLean/Kernels/TorchSum/SpecV2.lean` | **Frozen statements** (namespace `FPLean.TorchSum.V2`): reference budget, `SumPost`, `TorchSumContractV2`, binary `VisContractV2_SVE128` / `_DEFAULT`. Does **not** import `Schedule.lean`. |
| `lean/FPLean/Kernels/TorchSum/T1V2.lean` | **Versioned** T1 in the v2 shape: `accSum`, `accFlags`, `VisT1V2_SVE128` / `_DEFAULT`. Names the schedule model. |
| `lean/FPLean/Kernels/TorchSum/Proofs/SpecialV2.lean` | FPSR flag lemma for `fpAdd`, quiet-NaN lemma, signed zeros, the sign of `∞` on generic trees. |
| `lean/FPLean/Kernels/TorchSum/Proofs/ContractV2.lean` | Certification of the schedule against the frozen budget, the model contract v2, and v2 ⇒ v1 at model level. |
| `lean/FPLean/Kernels/TorchSum/Proofs/BinaryV2.lean` | Monotonicity of `subroutineOkExt`, T1 ⇒ binary contract v2, and v2 ⇒ v1 at binary level. |
| `lean/FPLean/Kernels/TorchSum/Proofs/RealisableV2.lean` | A satisfiable precondition has `in + 4n ≤ 2^48`, so `n ≤ 2^46`. |
| `lean/FPLean/Kernels/TorchSum/Proofs/WitnessV2.lean` | Non-vacuity witnesses. |
| `lean/FPLean/Kernels/TorchSum/Proofs/MutantsV2.lean` | Mutant kills: concrete wrong outputs that v2 (and v2.1) reject (§8). |
| `lean/FPLean/Kernels/TorchSum/Proofs/BudgetCounterexample.lean` | The review counterexample S10: a depth-3 budget at `n = 4` is false of the model (§5 item 1). |
| `lean/FPLean/Kernels/TorchSum/SpecV2_1.lean` | **Draft v2.1 statements** (namespace `FPLean.TorchSum.V2_1`), PROPOSED, for the owner to choose (§7). |
| `lean/FPLean/Kernels/TorchSum/Proofs/SpecialV2_1.lean`, `Proofs/ContractV2_1.lean` | v2.1 lemmas (no `UFC`, `+0` for signed zeros, sign of `∞`), the model contract v2.1, v2.1 ⇒ v2, T1 ⇒ binary v2.1. |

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

This certificate is a statement in its own hashed file, `Kernels/TorchSum/CertificateV2.lean` (moved out of `Proofs/` in round 2); its proofs are in `Proofs/`.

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
| 2 | `ModelContract v` includes `Schedule_Coverage`, `Schedule_Depth` | `TorchSumContractV2 f` is about input/output only. Coverage and depth form the **certificate** `ScheduleCertifiesV2` (statement in `Kernels/TorchSum/CertificateV2.lean`, proof in `Proofs/ContractV2.lean`) | Astra **B4** ("ModelContract also embeds structural properties of the current schedule") |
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
`fpAdd_flags_just` uses only `{propext, Quot.sound}`. To reproduce, run the axiom audit as CI does
(`lake build AxiomAuditBuild`, after removing `.lake/build/lib/lean/AxiomAuditBuild*`), or
`#print axioms <name>` in a file that imports the module. There is no `sorry`, `native_decide`,
`bv_decide`, `axiom` or `extern`, and `ci/lint.sh` passes.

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

   An earlier version of this item suggested a tighter budget of depth 3 at `n = 4`. That is
   **withdrawn**: it is false for a general initial `o`. Review counterexample S10: `x = [1, b, b, b]`,
   `o = b`, `b = 0x33800001`. The model call returns `0x3F800004`. The error is `≈ 3.99999952·u`,
   above the depth-3 allowance `((1+u)^3 − 1)(|o| + Σ|xᵢ|) ≈ 3.00000089·u`. Proved in
   `Proofs/BudgetCounterexample.lean`:
   - `s10_eval`: the model result is `0x3F800004` (`decide +kernel`);
   - `s10_not_depth3 : ¬ V2.AccuracyPost 3 s10b 4 s10x (accSum .neonWheel s10b 4 s10x)` (the input is
     admissible for depth 3);
   - `s10_depth4`: the depth-4 bound holds at this input;
   - `s10_frozen_budget`: `refDepthD 4 = 15` and the v2 accuracy clause holds there (an instance of
     `accSum_sumPost`).

   **Recommendation:** keep the frozen `refDepthD`.
2. **The `∞` sign condition** (clause 6) is a sufficient condition. It requires the finite parts,
   with infinities replaced by `+0`, to satisfy the power-form no-overflow test with `D(n)`. Inputs
   such as `[+∞, maxFinite, 0, 0]` return `+∞`, but v2 also accepts `−∞`
   (`v2_allows_negInf_maxFinite`). The draft v2.1 (§7) adds a sign-based clause that decides these
   inputs.
3. **FPSR.** v2 says only "only `IOC|OFC|UFC|IXC` may be set; nothing is cleared". `UFC` is in
   fact never set: `fpAdd32_noUFC` (§7) proves it for binary32 addition with `FPCR = 0`. The draft
   v2.1 uses the mask `IOC|OFC|IXC`. Other stronger facts are possible but not stated. One example:
   admissible inputs never set `IOC` or `OFC`. Should they be added?
4. **General `o`.** v2 specifies the binary for any initial `*out`. `torch.sum` itself always passes
   `+0` (`fill_(0)`). Keep the generalisation: it costs nothing in the proofs, and it makes the
   binary contract independent of a trusted dispatch fact. Or restrict to `o = +0` as in v1.
5. **Signed zeros with `o = −0`.** For all-zero inputs the model returns `+0` even when `o = −0`,
   because every accumulator starts from `+0`. v2 promises only "a zero" in that case. The
   zero-rootedness lemma is now proved (`innerTree_posZ`, `eval_posZ`), and the draft v2.1 promises
   `+0` (§7).
6. **Effective domain.** The formal bound stays at `n < 2^61`, which comes from the signed
   arithmetic. The realisable domain is `n < 2^46`, and `n ≤ 2^46` is proved. Should the
   precondition state `inP + 4n ≤ 2^48` directly? It is equivalent for satisfiable calls.
7. **Root imports.** Done: the v2, v2.1, v2.2, mutant and counterexample modules are imported from
   `lean/FPLean.lean` (the audit fails on any module under `lean/FPLean/` it does not import).

## 6. Build and cost

- **Build:** `lake build FPLean.Kernels.TorchSum.Proofs.WitnessV2 FPLean.Kernels.TorchSum.Proofs.RealisableV2`
  builds the 7 v2 modules. The incremental build took about 21 s wall.
- **Agent wall-clock:** about 0.5 h.
- **Proof iterations:** about 30 `lake env lean` runs. The ones that needed real work were:
  - the `fpAdd` flag lemma, which took about 7 attempts to find a tactic shape that does not blow up on `roundDyadic`;
  - the quiet-NaN lemma, which hit a `2^128 : ℝ` recursion-depth issue, avoided by case-splitting on finiteness instead;
  - the unifier hints in `BinaryV2`.

## 7. v2 → v2.1 (owner options, round 2)

Draft only. `SpecV2_1.lean` is PROPOSED and sits beside v2; v2 is unchanged. It reuses v2's
vocabulary and accuracy clauses and changes the special values and the FPSR mask. The review items
are Astra round 2 S9 and Fable round 2 N-6.

| Clause | v2 | v2.1 | Status | Evidence |
|---|---|---|---|---|
| Signed zeros | all signed zeros ⇒ `r` is a zero; `r = +0` if `o = +0` | all signed zeros ⇒ `r = +0`, for either sign of `o` | proved at model level; binary unproved (follows from T1) | `accSum_zero_V2_1` (`Proofs/ContractV2_1.lean`); `innerTree_posZ`, `eval_posZ` (`Proofs/SpecialV2_1.lean`); model value `negZeros_negO_eval` (`Proofs/MutantsV2.lean`) |
| Sign of `∞` | clause 6: no NaN, one infinity sign, and the finite parts pass the no-overflow test | clause 6 kept; new clauses 7/8: some `+∞` and every input `+∞` or finite `≥ 0` ⇒ `r = +∞` (symmetric for `−∞`, finite `≤ 0`) | proved at model level; binary unproved (follows from T1) | `accSum_infOf`, `accSum_specialV2_1` (`Proofs/ContractV2_1.lean`); `fadd32_sameSide`, `eval_sameSide` (`Proofs/SpecialV2_1.lean`) |
| FPSR | only `IOC|OFC|UFC|IXC` (`0x1D`) gained | only `IOC|OFC|IXC` (`0x15`) gained | `UFC`-freedom of `fpAdd` proved; binary unproved (follows from T1) | `fpAdd32_noUFC`, `accFlags_justV2_1` (`Proofs/SpecialV2_1.lean`) |
| NaN, non-finite, `+∞` with `−∞` | clauses 2–5 | unchanged | proved at model level | `accSum_specialV2_1` |
| Accuracy (three forms) | as in §1 | unchanged | proved at model level | `accSum_sumPostV2_1` |
| Model contract | `TorchSumContractV2` | `TorchSumContractV2_1` | proved | `torchSumContractV2_1_neonWheel` |
| v2.1 ⇒ v2 | — | every v2.1 post, model contract, FPSR policy and binary contract implies the v2 one | proved | `sumPost_of_V2_1`, `torchSumContractV2_of_V2_1`, `fpsrPost_of_V2_1`, `visContractV2_of_V2_1` |
| T1 ⇒ binary v2.1 | `visContractV2_of_visT1V2` | `visContractV2_1_of_visT1V2` (and `_SVE128`, `_DEFAULT`) | proved; T1 itself unproved | `Proofs/ContractV2_1.lean` |

**Why each new clause holds.**
- *Signed zeros.* `final_acc` starts as `+0`: `movi v2.2s, #0` (SVE128 `0x33dc78c`, and `0x33dc8d4`
  when there is no scalar tail) and `movi v1.2s, #0` (DEFAULT `0x4fc2ad4`). Every later addition of
  the inner sum has the running `final_acc` as an operand: the scalar tail (`FADDA` or `fadd s1, s1,
  s2`) and the eight horizontal additions. Under RNE `(+0) + (±0) = (±0) + (+0) = +0`. So
  `inner = +0` on all-signed-zero input, and `*out + inner = (±0) + (+0) = +0`. In the model this is
  `SumTree.posZ`: the tree contains at least one `+0` constant node (one suffices: under RNE an addition with a `+0` operand and a signed-zero operand gives `+0`, and the `+0` propagates to the root). `innerTree_posZ` proves it for every inner
  tree of the NEON family.
- *Sign of `∞`.* If every operand is `+∞` or finite `≥ 0`, so is the RNE sum. Rounding keeps the sign
  of the exact sum, an overflow of a non-negative sum is `+∞`, and `+∞ + y = +∞` for such `y`. So no
  subtree produces `−∞` or NaN. One input is `+∞`, so the result is not finite, hence `+∞`. The
  clause decides `[+∞, maxFinite, 0, 0]`, which v2 leaves open. *Not taken:* "the negative finite
  parts cannot overflow, `(1+u)^D · Σ|negative finite parts| < 2^128 − 2^103`, ⇒ `+∞`". It is
  also true, but its proof needs monotonicity of RNE addition, which is not formalised.
- *No `UFC`.* AlphaProof Code's `roundDyadic` sets `UFC` only for a result that is tiny **and**
  inexact (`FZ = 0`). In `addFiniteDyadic`, when the exponents differ by at most 52 the exact sum is
  passed: the sticky bit is clear and the exponent is at least `-149`, so a tiny result is exact.
  When they differ by more, the sum has at least 52 significant bits and is not tiny. The
  `processNaNs2`, infinity and zero branches return `0` or `IOC`. Proved for every operand pair
  (`roundDyadic32_noUFC`, `addFiniteDyadic32_noUFC`, `fpAdd32_noUFC`), by reasoning on the
  definitions, not by enumeration.

**Owner decision.** Adopt v2.1 as the contract, or keep v2. Adopting it costs Phase 2 nothing beyond
T1 (`visContractV2_1_of_visT1V2`).

The modules are imported from `lean/FPLean.lean` and audited; their headline theorems are in
`ci/audit_required.txt`.

## 8. Mutant kills

Each row is a theorem in `Proofs/MutantsV2.lean`: a concrete wrong output that the post rejects
(`n = 4`).

| Mutant | Input | v2 | v2.1 | Theorem(s) |
|---|---|---|---|---|
| `−0` returned | `[+0, +0, +0, +0]`, `o = +0` | rejected | rejected | `v2_kills_negZero` |
| signalling NaN returned unchanged | `[0x7F800001, +0, +0, +0]`, `o = +0` | rejected | rejected | `v2_kills_sNaN` |
| `−∞` returned | `[+∞, +0, +0, +0]`, `o = +0` | rejected | rejected | `v2_kills_negInf` |
| `−∞` returned | `[+∞, maxFinite, +0, +0]`, `o = +0` | **accepted** | rejected | `v2_allows_negInf_maxFinite`, `v2_1_kills_negInf_maxFinite` (model: `wMax_eval`, `+∞`) |
| `−0` returned | `[−0, −0, −0, −0]`, `o = −0` | **accepted** | rejected | `v2_allows_negZero_negO`, `v2_1_kills_negZero_negO` (model: `negZeros_negO_eval`, `+0`) |

The v2 rejections carry over to v2.1 through `sumPost_of_V2_1`.

## 9. v2.1 → v2.2 (owner option, round 3): the sign of ∞

Draft only. `SpecV2_2.lean` is PROPOSED and sits beside v2 and v2.1, which are unchanged. It answers
Astra round 3 S13: v2.1 decides the sign of an infinite result only when the *whole* finite part
passes the no-overflow test (clause 6) or when every finite input already has the infinity's sign
(clauses 7/8). v2.2 decides it under a proved **sufficient** condition: the budget-scaled
opposite-sign finite parts pass the no-overflow test. The test is not necessary: it does not decide
every input on which opposite-sign overflow is impossible (see *Scope* below).

**The clause** (`V2_2.InfSignPost`; `SumPostV2_2 := SumPostV2_1 ∧ InfSignPost`, so every v2.1 clause is
kept). For every infinity `inf`: if some input (`o` or an `xᵢ`) is `inf`, and every input is finite or
equal to `inf` (no NaN, no opposite infinity), and

`(1+u)^D(n) · (|opp o| + Σ_{i<n} |opp xᵢ|) < 2^128 − 2^103`,

then `r = inf`. Here `opp a` (`V2_2.oppFinPart inf a`) is `a` if `a` is finite and its sign bit
differs from `inf`'s, and `+0` otherwise; `D(n) = refDepthD n` is v2's frozen budget, unchanged.

**Why this condition.** With no NaN and no opposite infinity among the inputs, the result can have
the wrong sign only if some addition of two finite values overflows in the opposite direction:
`inf + finite = inf` and `inf + inf = inf`. Take `+∞`. Replace every non-negative input by `+0`
and keep the negative ones: this is the tree on the opposite-sign parts. RNE rounding is
monotone, so by induction on the summation tree every node of the real evaluation is either `+∞` or
a finite value at least the same node of that tree (`GenericInf.eval_lower`). The test above is v2's
sufficient no-overflow test (the one the accuracy clauses use, with the same budget) applied to the
opposite-sign parts, so that tree never overflows, and no node of the real evaluation reaches `−∞`.
One input is `+∞`, so the result is not finite, hence `+∞`. The test reads only the opposite-sign
inputs, so large inputs of the infinity's own sign never block it. It is no stronger than needed for
this proof, and it is decidable from the inputs alone. It contains v2.1's three sign-of-`∞` clauses:
`|opp a| ≤ |fin a|` gives clause 6, and under clauses 7/8 every opposite-sign part is a zero
(`infSignPost_imp_V2_1_clauses`).

**Status: proved at the model level; nothing open.** Binary level unproved, as for v2 and v2.1; it
follows from T1.

| Statement | Theorem (`Proofs/ContractV2_2.lean`) |
|---|---|
| RNE rounding is monotone below the overflow threshold | `roundRNE32_mono` (from the nearest-value property `roundRNE32_nearest`) |
| One addition: lower bound or `inf` | `fadd32_lower` |
| Any summation tree: `inf`, or finite and at least the opposite-sign tree | `GenericInf.eval_lower` |
| One call satisfies the clause, every Neon-family variant (`Variant.IsNeonFamily`, including `neonWheel`), any initial `o`, nonempty calls (`n ≥ 1`) | `accSum_infSign`, `accSum_sumPostV2_2` |
| Model contract v2.2 | `torchSumContractV2_2_neonWheel` |
| v2.2 ⇒ v2.1 (post, model contract, binary contract) | `sumPostV2_1_of_V2_2`, `torchSumContractV2_1_of_V2_2`, `visContractV2_1_of_V2_2` (and `_SVE128`, `_DEFAULT`) |
| The new clause contains v2.1's clauses 6, 7, 8 | `infSignPost_imp_V2_1_clauses` |
| T1 (v2 shape) ⇒ binary contract v2.2 | `visContractV2_2_of_visT1V2` (and `_SVE128`, `_DEFAULT`) |

The obstacle noted in §7 (monotonicity of RNE addition) is gone: monotonicity of `roundRNE32` follows
in a few lines from the nearest-value property already proved in `Lemmas/RoundRNE32Props.lean`, and
the overflow case needs only `roundRNE32_lt_iff`. All theorems above depend only on `propext`,
`Classical.choice` and `Quot.sound`.

**Astra's example.** `o = +0`, `x = [+∞, maxFinite, −1, +0]` (`V2_2.astraX`). The only negative finite
input is `−1`, and `(1+u)^15 · 1 < 2^128 − 2^103`, so v2.2 requires `+∞` and rejects `−∞`
(`v2_2_kills_negInf_astra`). v2.1 accepts `−∞` (`v2_1_allows_negInf_astra`): clause 6 fails its test
at `maxFinite`, clause 7 fails on `−1`, clause 8 needs a `−∞` input. The model returns `+∞`
(`astraX_eval`).

| Mutant | Input | v2 | v2.1 | v2.2 | Theorem(s) |
|---|---|---|---|---|---|
| `−∞` returned | `[+∞, maxFinite, −1, +0]`, `o = +0` | accepted | **accepted** | rejected | `v2_1_allows_negInf_astra` (v2 accepts too, via `sumPost_of_V2_1`), `v2_2_kills_negInf_astra` |

**Owner decision.** Adopt v2.2, v2.1 or v2. Adopting v2.2 costs Phase 2 nothing beyond T1
(`visContractV2_2_of_visT1V2`).

**Scope (round 4).** The budget test is sufficient, not necessary. Example (round-4 review):
`o = +0`, `x = [+∞, −maxFinite, +0, +0]`. No addition can overflow downwards (argued, not proved:
the negative finite inputs total `−maxFinite`), but `(1+u)^15 · maxFinite ≥ 2^128 − 2^103`, so the test fails, clauses 6–8
do not apply, and v2.2 still accepts `−∞` (`v2_2_allows_negInf_negMax`, `Proofs/ContractV2_2Scope.lean`). The model returns `+∞` (`negMax_eval`). A clause that decides every case
where opposite-sign overflow is impossible would be stronger; whether to require it is part of owner
decision 1. The model-level theorems cover every Neon-family variant (`IsNeonFamily`, including
`neonWheel`), not the other variants `Schedule.lean` defines; the general-`o` form holds for nonempty
calls, and the model contract fixes `o = +0`.
