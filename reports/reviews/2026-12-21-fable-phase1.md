# Fable review of Phase 1 / Checkpoint 1 (2026-12-21)

The reviewer was an independent Claude Fable agent, asked to "do not flatter". It built the main
modules, read the vendor `Step`, `StepReaches` and `Specs.Dsl` definitions and the statements, and
probed `decodeExt` and `depthD`. Condensed faithfully; the severities are the reviewer's.

**Verdict.** The proved work is sound: no vacuity, no hidden weakening, no unsound trusted definition,
and T-3 is faithful to the ASL. The flagship binary statement (`VisT1`) is **not ready for approval**:
it is unproved, has no witness, is not pinned to bytes, and its judgment exists in two copies. The
Phase 2 estimate is still not evidence-based, because the SVE tail path has not been spiked.

## 1. Statements

- **T-3 `ISAExt.lean` is faithful.**
  - The decode masks are correct.
  - `execFaddV4S` and `execFaddaS` match the ASL: operand order, element order, inactive elements
    skipped, `VL/32` elements, predicate bit `4e`, zero-extension and Z-high clearing.
  - FPSR is one OR, which is right for FPCR = 0.
  - Under `StepExt`, faults and halts on unclaimed words are excluded by `StepReachesExt` plus
    `SubroutineOutcome`.
  - minor: there is no `CheckSVEEnabled` or streaming-mode UNDEF; list them as not covered.
  - minor: cosim never uses Rd = Rn at single-instruction level.
- **Contract part (a) is right.** `Admissible` is a correct no-overflow condition, and `depthD` is
  exactly what the theorems use.
  - minor: `depthD` counts additions of `+0`, so it is loose for small n (D(4) = 15 against
    `depthNZ` = 3). Decide before freezing.
  - minor: the docstring's description of the `+9` is inconsistent.
- **Part (b)** matches the SVE128 disassembly: 176-byte frame, no calls, read-only input not vacuous.
  - **major:** `VisT1` is unproved, has no witness, and its `code` is a free parameter with no wheel
    bytes link.
  - **major:** `subroutineOkExt` has two non-identical copies, both outside `Trusted/`, and nothing
    relates them.
  - minor:
    - `VL128` is also demanded for DEFAULT;
    - generalise `*out = +0` to any `o` with `r = o ⊕ inner`;
    - state the x1/x2 and `visMaxN` bounds from the binary's signed arithmetic.
  - The FPSR policy (exact OR in T1, "only set" in the contract): approve.
- **Skeleton (`SpecTrusted.lean`):** correct and strong. minor: input buffers need exclusive
  read-write ownership.
- **VSum:** proved. minor: no witness. **major:** the report overstates it as demonstrating the
  flagship route; it has one vector FADD, one accumulator and no SVE state.
- **Bridge and T2.** minor:
  - `FaddV4S_Lane` and `Fadda_Fold` omit FPSR from the proposition;
  - the two `SumTree` types are not unified.

## 2. Trusted base

- Approve T-3 and T-4. minor: add the note that `Program.pureMem` has no signals or pre-emption.
- T-5: fine for the spikes; it does not cover the wheel.
- **major: do not approve T-6 as one row.** It bundles five facts read from source.
- T-7: fine as a hypothesis.
- T-8: do not approve until there is a single definition in `Trusted/`.
- Missing rows:
  - wheel bytes → `code`;
  - the compiled `lean_exe` model used for cosim digests;
  - FPCR = 0 at kernel entry (probed only from Python).

## 3. Numbers

- FP cosim: backed.
- minor: the data-path total is **1.01·10^7**, not 1.11·10^7.
- **major:** the brief's ≥10^7 per form on hardware is **not met for the data-path forms** (10^6 each,
  `ptrue` 10^5), and the report did not say so.
- minor: "all other data-path forms" overclaims. The `stp/ldp d` saves, `ldr/str x` and integer forms
  are absent.
- minor: the sensitivity claim has no committed log.
- minor: lp5 has 16 cases (about 100 were asked for), the comparison artefacts were not committed, and
  lp ≥ 6 is untested.

## 4. Overclaims in `phase1.md`

- **major:** §6.1 "route chosen and demonstrated … 2–4 agent-days" is not supported. The spike does not
  touch SVE/P-register stepping, an FADDA boundary, 32 live 128-bit accumulators with spills, or the
  cascade invariant.
- minor:
  - §7 still offers the ProofLib-form statements;
  - "exact closed form": only `≤` is proved;
  - §8 has no summary.

## 5. Recommendations for Checkpoint 1

**Approve:**
- the bridge and T2 statements;
- `Schedule.lean` as the versioned L1 model;
- contract part (a), after the `depth` versus `depthNZ` decision;
- `SumT1Trusted` and `SkeletonSumTrusted`;
- T-3, T-4, T-5 (spikes only) and T-7;
- the FPSR policy;
- the scope hypotheses.

**Do not approve yet:**
- `VisT1`, `VisContract`, `visSpec` (a draft shape);
- T-6 and T-8;
- the ProofLib-form spike statements;
- the 2–4 day estimate.

**Phase 2 start, in order:**
1. Move one `subroutineOkExt` (with `entryInv`) into `Trusted/`.
2. Pin the wheel bytes with a sha chain.
3. Prove a `VisT1` witness.
4. **Spike the SVE tail:** T1 for the 8-instruction `tail` program over `StepReachesExt`.
5. Consider proving DEFAULT first.
6. Kernel-evaluate the flagship at fixed n against `torchSum`.
7. Generalise `*out`.
8. Raise data-path cosim to 10^7 per form and add the missing forms.

**Biggest risks:**
- the cascade invariant;
- SVE stepping in ProofLib;
- read-only input through adequacy;
- brittleness across 73 boundaries.
