# Task brief: Phase 2 de-risking spikes (VM session)

Written 2026-12-22 by the orchestrating session.

## Why

Checkpoint 1 is closed:
- The owner's decisions are in `reports/decisions/2026-12-22-checkpoint1.md`.
- The approved statements are frozen at `approved/cp1` (`1c547cf`).

Decision 8 funds **only** the two de-risking spikes of `reports/phase1.md` §6.1, followed by a re-estimate of
Phase 2. Then the work stops for the owner. This brief is that work and nothing more.

## Rules

All rules apply (PLAN.md §2, `tasks/PHASE0_1.md` §1):
- no co-author lines or AI mentions in commits;
- no reviewer names in commit messages;
- push only to `vm/work`;
- no `sorry`, new axioms, `native_decide` or `implemented_by`;
- decline rather than guess;
- log costs.

Specific to this brief:
- **Approved files are frozen.** Do not edit any file the comparator compares; the `approved-statements` job
  would fail. If a spike needs a change to an approved statement or its vocabulary, stop and report it. That is
  an owner decision (S5).
- **Spikes are evidence.** Put each spike under `lean/FPLean/Spikes/<Name>/`, with the header
  `-- STATUS: EVIDENCE (not an approved statement)`. New statement-shaped files need the header and an entry in
  `ci/statements.sha256`.
- **Stop rules S1–S5 of `tasks/PHASE0_1.md` §4 still apply.**

Start by fast-forwarding `vm/work` to `origin/main`.

## Items

0. **Housekeeping.** `OPERATING_PLAN.md:167` says the `approved/*` ruleset lets the repository admin create
   refs. Correct it to the setup recorded at the end of the decision record:
   - no bypass actor;
   - a new `approved/cpN` needs the owner to edit the ruleset.

   Text only.

1. **Spike A: unrolled 8-accumulator body as one ProofLib segment.**
   - **What to prove.** Take the flagship's unrolled main-loop body, the 8-accumulator vector `FADD` block of
     `vectorized_inner_sum`'s SVE128 variant, from the pinned wheel bytes. Prove one full iteration of it as a
     **single** ProofLib segment over `StepExt`:
     - the pre and post state the accumulator lanes as the schedule model's `SumTree` values for that
       iteration;
     - the pointer and counter advance as expected.

     Use the segment-and-glue route (decision 7).
   - **What to measure:**
     - wall-clock per build;
     - peak RSS (`/usr/bin/time -v`);
     - number of builds to the first green proof;
     - lines of proof per instruction;
     - whether the 72 FADD crossing sites and up to 32 live vector registers fit in one segment, or must be split.
   - **Time box:** 8 hours of wall-clock work. If it is not proved by then, stop the spike and record:
     - how far it got;
     - the measured per-build cost;
     - the blocker.

     A partial result with measurements is a valid outcome.

2. **Spike B: one cascade promotion step against `Schedule.addRows`.**
   - **What to prove.** Prove one promotion step of the 4-level cascade: the point where a full level's
     accumulators are folded into the next level. Two parts:
     - **Model level.** Show it matches `Schedule.addRows` / `schedule` (`Schedule.lean:144-180`). This is the
       invariant step the §6.1 estimate calls dominant (15–25 h).
     - **Code level.** Connect it to the corresponding code segment, if that fits inside the time box.
   - **What to measure.** The same as Spike A, plus:
     - the shape of the loop invariant you needed;
     - whether it generalises to all levels without per-level proofs.
   - **Time box:** 8 hours, with the same partial-result rule.

3. **Re-estimate (decision 8).** Write `reports/phase2_estimate.md`:
   - **Updated §6.1 terms.** Replace the guessed terms of the §6.1 estimate with the spikes' measurements. Show
     each term with its basis (measured or still guessed).
   - **The total.** Give a central estimate and a range for the binary T1 of the flagship. Include:
     - `row_sum` (n < 4) as a separate line;
     - the first-return corollary of decision 3a(iii) as a separate line.
   - **Next steps.** Name the biggest remaining unknown and the cheapest next step that would shrink it.
   - **Route check.** Say whether segment-and-glue still looks right, or whether the patched-decoder route (b)
     should be costed.
4. **Close.**
   - Green CI on the head commit, with `approved-statements` green.
   - Log costs in `LOG.md`.
   - No self-review.
   - Stop. Do not start Phase 2 proper, and summarise:
     - each spike's outcome;
     - the measurements;
     - the new estimate;
     - any owner decision that came up.
