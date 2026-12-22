# Phase 2: integration-skeleton spike (owner-funded, time box 4 h)

**Owner decision (2026-12-22):** "run the 4h spike", recommended in `reports/phase2_estimate.md` §4 and by both reviews of the spikes. Phase 2 proper is **not** funded: stop at item 5.

**Goal.** Turn the largest guessed term, integration (8–16 h in the corrected estimate), into a measured top layer plus a list of region lemmas. Prove the flagship statement `VisT1V2_SVE128` (`lean/FPLean/Kernels/TorchSum/T1V2.lean:56`; STATUS PROPOSED — binary-level statements are not approved, decision 2 of Checkpoint 1; an earlier version of this line wrongly called it approved) from explicit per-region hypotheses.

## Rules
- PLAN.md §2 and stop rules S1–S5 apply. Approved files are frozen. If the skeleton needs any approved statement changed, that is an S5 stop: record why and stop.
- Put the work in `lean/FPLean/Spikes/Integration/` with STATUS EVIDENCE headers. Add `statements.sha256` entries and an `AxiomCheck.lean` gating the headline theorem.
- **No silent or oversized assumptions.** Each region hypothesis must:
  - be `StepReachesExt`-shaped over one contiguous code region (or a named loop over one) of the 369-instruction map in `reports/phase2_estimate.md` §2;
  - have a pre- and postcondition that speaks only about that region's entry and exit;
  - not mention `VisT1V2*`, `visSpec`, the whole function or the final result.

  Put all region hypotheses in one structure, say `RegionFacts code`, so the headline reads `RegionFacts code → VisT1V2_SVE128 code`. Glue facts that are not about code (model equalities, FPSR folding, arithmetic) must be **proved**, not assumed. If one does not fit in the time box, make it a separately named hypothesis in a second structure (`ModelFacts`) and say so.

## Items
0. **Region table.** Write a table that maps each `RegionFacts` field to its address range, instruction count and covering spike lemma, if one exists. The fields together must cover all 369 instructions exactly once, or each gap must be stated with a reason. Put the table in the module doc and in the report.
1. **Skeleton theorem.** `skeleton : RegionFacts code → VisT1V2_SVE128 code` (with `ModelFacts` if needed). It must cover:
   - the `subroutineOkExt` / `visSpec` judgment glue, including the entry-side ProofLib → block direction, which no spike has proved;
   - the stack frame and callee-saved registers;
   - the entry regimes: n < 96, small `lp`, no full block, the remainders;
   - the model equality with `innerTree .neonWheel n`;
   - the FPSR OR across blocks.

   A partial result is valid. If the time box runs out, report which of these five parts closed and which are open, and why.
2. **Shape check against the proved spikes.** Discharge the body-loop and promotion fields of `RegionFacts` from `bodyLoop` / `bodyIter` and `promoteStep`, or show the exact adapter needed. If a field's shape cannot be met by those lemmas, change the field rather than the lemma, and record it. This check shows that the hypotheses are the right shape, not just convenient.
3. **Stretch, only if 1 and 2 close inside about 3 h:** the stack-writing `Tr` and the outer block iteration `0x500 → 0x63c`, covering the spills at 0x508/0x50c and the reloads at 0x574/0x57c. Partial is fine; record how far it got.
4. **Update `reports/phase2_estimate.md`** with measured numbers for the integration term (wall clock, builds, peak RSS, lines). List each open `RegionFacts` field and `ModelFacts` item with a size estimate based on the two spikes' measured rates. Recompute the totals and say which ranges are now measured and which are still guessed.
5. **Close.** Lint and the local gates (statements, axiom audit, approved-declarations), push `vm/work`, wait for green CI including `approved-statements`, log costs in LOG.md and stop with a short summary: what closed, the region list, the new numbers and any owner decisions. Do not start the region lemmas.
