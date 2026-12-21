# Task brief: Checkpoint 1 corrections (VM session)

Written 2026-12-21 by the orchestrating session. Phase 0 and Phase 1 are merged into `main` at
`af588e6`. The independent Astra review, `reports/reviews/2026-12-21-astra-checkpoint1.md`, found
errors in the Phase 1 deliverables that must be fixed before the owner is asked to approve anything.
This pass finishes Phase 1; it is not Phase 2. All rules in `tasks/PHASE0_1.md` §1 and `PLAN.md` §2
still apply:
- no co-author line and no mention of Claude or AI in commits;
- push only to `vm/work`;
- every statement stays `PROPOSED`;
- never weaken a statement;
- no edits to vendored code.

Start by fast-forwarding `vm/work` to `origin/main`. Then read the Astra review in full.

The orchestrator checked three of its claims, and they are **true**:
- Runs 50699988780 and 50705352114 ran on **Neoverse-V3**, not N2.
- `ci/AxiomAuditBuild.lean` skips `name.isInternalDetail`.
- `depthD` depends on `levelPower` from `Schedule.lean`.

Verify the others yourself before acting. If you think a finding is wrong, show it with evidence; do
not just assert it.

## Items, in order

1. **Evidence corrections (B1, S4, N3).**
   - Re-run the source-order comparison and settle 263 against 123,701 mismatches.
   - Fix `compare_sum.py`:
     - use `zip_longest` and fail on a length mismatch;
     - classify NaN sign, quiet-bit and payload differences separately;
     - archive the model-output digests.
   - Correct every CPU attribution:
     - name the CPU for each run;
     - state whether the conformance and data-path results hold on N2. If they don't, re-run on N2;
       you can re-run until GitHub assigns an N2 runner, and must record the CPU per run.
   - Correct the lp5 element count and n range, the description of the FADDA directed placement and
     of the "exact tail" corpus, D(2^31), and the direction of the Astra-bound remark.
2. **CI gates that cannot pass after a mismatch (B2).**
   - Experiment scripts must propagate failures.
   - Expected digests must be regenerated from the current Lean model in CI, or bound to its hash.
   - Torch conformance must compare against the Lean model and fail on a mismatch.
   - Show each gate failing on a planted mismatch; log the result, then revert the plant.
3. **Axiom audit (S1).**
   - Remove the `isInternalDetail` exclusion.
   - Reject any `axiom` declaration in `FPLean.*`, and add `axiom` to the lint.
   - Check that every module under `lean/FPLean` is imported.
   - Add fixtures that must fail: a private theorem and a `proof_42`-named theorem using a bad axiom.
     Keep them out of the default build; run them in a CI step that expects failure.
4. **TRUSTED.md accuracy (B3, T-6).**
   - Correct T-4: `pureMem` includes the modelled syscall table; it is not "no syscalls". Either
     prove that the kernels execute no `SVC`, or state the assumption.
   - Document the unlimited-resource and address-space hypotheses.
   - Narrow the "touches only visPre" claim.
   - Split T-6 into one row per fact, fix the n = 0 path, and add the BF16 capability condition.
   - Unify the two `subroutineOkExt` copies into `lean/FPLean/Trusted/` (T-8).
5. **Contract v2, as a new PROPOSED file beside v1; do not delete v1 (B4, S2, S3).**
   - Make the accuracy budget independent of `Schedule.lean`: a frozen reference `depthD` with its
     whole dependency closure in the spec. A schedule certifies against it.
   - Give unconditional machine safety (termination, no fault, ABI, frame) for all valid calls,
     including NaN, ∞ and overflow inputs. Accuracy is conditional on admissibility.
   - Specify the special values:
     - `+0` for every all-signed-zero input;
     - a quiet NaN out when any NaN is in;
     - the ∞ sign where it is determined;
     - FPSR changes restricted to the justified cumulative exception bits.
   - Make the skeleton's primary guarantee the power-form bound, with γ as a conditional corollary.
   - Re-prove the model-level contract against v2. Write `reports/phase1/contract_v2.md`, with a table
     of the v1 → v2 differences and why each one changed.
6. **SVE-state spike (S5), as evidence for owner decision 3 only.**
   - Prove VL and P preservation through the prefix.
   - Run the predicated SVE128 tail (`whilelo`/`ld1w`/`fadda`, at most 2 iterations) as a full-state
     `StepReachesExt` block, and show re-entry into ProofLib.
   - Time-box: 6 agent-hours. If it does not close, write down exactly what blocks it. That is the
     deliverable.
   - Give a revised flagship estimate with its basis.
7. **Report.**
   - Update `reports/phase1.md` in place: corrected numbers and a "Corrections after Astra review"
     section.
   - Ask Fable to review the diff of this pass, and save the review as
     `reports/reviews/2026-12-21-fable-cp1-fixes.md`.
   - Log costs in `LOG.md`.
   - Stop. Do not start Phase 2.
