# Fable review of Phase 0 (2026-12-21)

The reviewer was an independent Claude Fable agent, asked to "do not flatter". It read the brief, the
reports and the PROPOSED statements, and built the bridge and T2 modules. The report is verbatim;
headings were normalised.

**Verdict.** GO is justified by the letter of G1–G4. The statements are mathematically sound and I
found no vacuity. But the one thing the flagship depends on was not spiked: T1 over code containing
`fadd v.4s`, which ProofLib cannot step. The Phase 0 cost data therefore does not transfer to the
flagship, and the revised estimates are not evidence-based.

What I checked: `lake build FPLean.Bridge.Proofs.FAdd32 FPLean.Lemmas.SumTreeProofs
FPLean.Lemmas.SumTreeWitness` succeeds, and every `*_holds` theorem for the PROPOSED statements exists.
I read the definitions; I did not re-run cosim or conformance. No commit message in the last 30
mentions Claude or a co-author.

## 1. Statements

**Bridge (`SpecFAdd32.lean`) is right.**
- `toReal32` is correct, including subnormals and −0 ↦ 0.
- `roundRNE32` is fine at 0 and symmetric for negatives.
- The threshold `2^128 − 2^103` is the correct RNE overflow boundary, and the tie at the threshold
  correctly overflows.
- R2 with no absolute term is correct and is the strong form.
- The Nearest, TieEven and Threshold sanity statements pin the definition adequately.

Bridge gaps:
- **minor** Finite non-zero `x + (−x)` giving +0 bits is not stated, so the bit-level
  characterisation is incomplete.
- **minor** IXC/UFC in the finite case are unstated.
- **minor** The proofs plus the two lemma files are 1,618 lines; the report says 1,775 (that figure
  includes the 157-line spec).
- **minor** The "201,024 pairs" and "ties-away mutant detected" claims appear only in `phase0.md`; no
  sub-report, script or LOG entry backs them.

**Generic T2 (`SpecSumTree.lean`, `SumTree.lean`) is right.**
- `depthNZ` is sound.
- `NoOverflow` covers every internal node.
- `SumTree_NoOverflowSuff` gives a checkable real-number precondition.
- The `n−1` in the foldl bound is correct.
- Witnesses exist.

T2 gaps:
- **major** Nothing connects T2 to the flagship yet. Leaves-permutation and the depth bound for
  `schedule v n` are not proved; the closed form is checked only for n ≤ 3000 plus 60 larger points.
- **minor** There are two `SumTree` types joined by `ofTorch`; unify them, or keep the map lemmas next
  to the statement.
- **minor** Astra's `3B + ⌊m/B³⌋ + 18` is valid, but for m < 4096 it gives 66 against a true 18–64.
  Use the exact form or `depthNZ`.

**L1 (`Schedule.lean`).**
- **minor** It has no `-- STATUS: PROPOSED` header and calls itself "Versioned, reviewed".
- **major** The model is wider than the function to be verified. `schedule` includes `rowSum` for
  n < 4, a different glue callback, and the `+0 ⊕ inner` step. `vectorized_inner_sum` has more inputs
  (`size1`, an `out` pointer it reads and writes, the caller's guarantee that `*out = +0`). A flagship
  T1 on that function covers n ≥ 4 only and has a write footprint. The contract must say so, or the
  caller must be verified too.
- **minor** There is no FPSR component; decide whether the flagship T1 specifies FPSR.

**Binary T1 (`Spikes/*/Spec.lean`, `AbiCallOk`).**
- `sumSpec`'s precondition is sound: n < 2^62 is forced, so there is no wrap vacuity.
- **major** The meaning of the Phase 0 T1 rests on untrusted definitions. `AbiCallOk` unfolds to
  `Reaches`, a continuation-passing Iris entailment over `ExecAt`, which is defined in ProofLib.
  "Terminates, returns to x30, cannot fault, frame preserved" follows only through an adequacy
  theorem.
  - The justification "`onExit` may be `False`" is not an argument by itself.
  - The uncommitted `Skeleton/SpecTrusted.lean` and `Adequacy.lean` restate the result with
    `Specs.Dsl.subroutine_ok` (`StepReaches` over `Arm64.Step`) via `abiCallOk_to_subroutine_ok`.
    Make that the only form offered for approval.
  - `Specs.Dsl` then joins the trusted base and needs a TRUSTED.md row.
- **minor** The trusted form demands full ownership of the buffer, so it loses the read-only fraction.

## 2. GO decision and overclaims

- G1, G2 and G4 hold. G3 holds literally: two unsupported forms.
- **major** "Supported" for `mov s,v.s[i]`, `whilelo`, `ld1w`, `ldp/ldur q` means only "decodes and
  does not raise on one test state". That is not semantic validation.
- **major** G3 counts evaluator support, not ProofLib stepper support. The stepper already fails on
  negative offsets under a symbolic base (`ldur q`). Stepper coverage for Q loads, lane moves, P
  registers and `whilelo` flags is unmeasured.
- **minor** "FPCR = 0 confirmed during `torch.sum`": the probe reads FPCR from Python before and after,
  not inside the kernel.
- **minor** `wheel_recon.md` §3 says 3 commuted adds; `l1_model.md` and `phase0.md` say 7.
- **minor** `level_power = 5` is exercised by exactly one conformance case and lp ≥ 6 by none. Add
  about 100 cases around 2^24 with special values.

## 3. Trust base: missing from the accounting

- **critical: the extension is a different machine.** `StepExt` is a separate relation, and ProofLib's
  `Reaches`, `AbiCallOk` and `sym_*` do not apply to it. The flagship's trusted base is therefore
  `StepExt`, its closure, and whatever glue composes ProofLib segments with extension steps.
- **major: bytes link.** For the wheel you need an entry for: wheel sha → `libtorch_cpu.so` sha →
  symbol `0x33dc3b0` → bytes, with the no-relocation checks done by script, and identity across Python
  tags.
- **major: dispatch facts.** Each needs its own trusted row:
  - one serial `loop(…, n, 1)` call;
  - `*out` pre-zeroed;
  - the n < 4 path;
  - the capability selected;
  - threads = 1 or n < 32,768.
- **minor: VL = 128.** Dispatch tests the max SVE length, so max = 128 implies VL = 128. Record that,
  and keep it as a hypothesis.
- **major: cosim coverage.** T-2 is backed by scalar FADD only. Every other data-path form the
  flagship uses is uncosimmed: `mov s,v.s[i]`, `ldp/ldur/stp q`, `movi`, `mov v.16b`, `whilelo`
  (including NZCV), `ld1w` with a partial predicate, `ldr s` post-index. T-3 hardware cosim is pending;
  QEMU is not an oracle.
- **minor:** `Program.pureMem` is a user-mode model with no signals or pre-emption.

## 4. Risks and recommendations

1. **critical:** do the missing decisive spike before Checkpoint 1. Prove an all-n T1 for a small real
   binary whose loop contains `fadd v.4s`, end to end under `StepExt`. Compare three routes:
   - (a) segment-and-glue via adequacy;
   - (b) instantiate ProofLib's generic layer with a `StepExt` machine;
   - (c) a minimal audited patch to a pinned vendor fork. This is an owner decision.
2. **major:** until then, treat the "3–6 weeks" estimate for the 369-instruction T1 as unsupported.
3. **major:** fix the flagship contract's shape now: n ≥ 4, `out` read and written, `size1 = 1`,
   VL = 128, FPSR policy, buffer ownership. State it in `subroutine_ok` form over `StepExt`.
4. **major:** prove the L1 structural lemmas (leaves permutation, depth bound) for all n early.
5. **major:** extend cosim to every FP-data-path form, including `whilelo` + `ld1w` + `fadda` with
   partial predicates on hardware.
6. **minor:** headers and wording in `Schedule.lean`; reconcile the line counts and the swap count;
   commit the 201,024-pair check script or drop the claim.

## Orchestrator response (actions taken)

See `reports/phase0.md` §10 and `reports/phase1.md`.
