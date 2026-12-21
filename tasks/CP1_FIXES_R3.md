# Task brief: Checkpoint 1 corrections, round 3 (VM session)

Written 2026-12-21 by the orchestrating session, as the next round of the owner's fix/review loop.
Round 2 is merged into `main` at `78a1f30`.

The round-3 reviews:
- `reports/reviews/2026-12-21-astra-round3.md`: blockers B8–B12, should-fix S13–S15, notes, and a
  review of §7.
- `reports/reviews/2026-12-21-fable-round3-independent.md`: blocker R3-1, should-fix R3-2–R3-5,
  notes, and corrections to §7.

Both agree that the Lean results hold and that no proof work is needed beyond item 4. Read both in
full. Where they overlap (B8 = R3-1, B9 ⊃ R3-3, B10 ⊃ R3-2, B11 = R3-5), do the stricter fix.

All earlier rules apply:
- no co-author lines;
- no reviewer names in commit messages;
- push only to `vm/work`;
- statements stay PROPOSED;
- never edit the meaning of an existing statement; draft a new version beside it instead.

Start by fast-forwarding `vm/work` to `origin/main`.

## Items

1. **First-return wording (B8 / R3-1).** Correct every remaining occurrence: at least
   `reports/phase1.md:54`, `:336` (mark it superseded) and the `VisContract` docstring in
   `TorchSum/Spec.lean:264-267`. Grep the whole repository for "first return". Update the statement
   hashes. The meaning is unchanged.
2. **Gates fail closed (B9, B10, R3-2, R3-3, R3-4).**
   - **Trap check.** Decide trap classes (SVC, HVC, SMC, BRK, HLT, UDF, undecodable) from the
     instruction **word** by encoding mask, covering every address in the scanned ranges. Never trust
     mnemonic text. Add negative fixtures `d4000001 .word 0xd4000001` and `d4000001 nop`.
   - **Wheel check.** `wheel_bytes.py` must require the complete recorded manifest of listings and
     ranges; a missing listing fails. Install torch once, pinned by URL and sha256, before any probe,
     with `--force-reinstall --no-deps` or a fresh venv.
   - **Model-dependency decision.**
     - `model_deps_changed.sh` and `model_hash.py` fail closed on any error.
     - Handle multiline imports, or use a conservative source superset.
     - Include `ci.yml` and the scripts themselves.
     - Decide "full" against the last commit whose full regeneration passed (a marker ref or the API),
       not against `github.event.before`.
   - **Model binding.** Its workers must propagate exit statuses (`set -euo pipefail` in every
     worker).
   - **Type hashes.** Raise `pp.maxSteps` and fail if any printed type contains `⋯`.
   - Plant one stale chunk **outside** the fast sample, plus each new fixture, and show that each
     fails. Revert, and record the runs.
3. **Pin what headline statements mean (B11 / R3-5, N-2).** Every definition that a headline theorem's
   type depends on must be in a hashed, STATUS-headed file. Examples:
   - `NoUFC`;
   - `RestrictedAt`, `SveP`, `RReachesExt`;
   - the mutant and witness inputs `wZeros`, `wSNaN`, `wMax`, `wNegZeros`, `s10b`, `s10x`, `wInf`.

   Move them, or hash their files, without changing their meaning. Add a check that walks each
   required theorem's type for constants and fails if any comes from an unhashed `FPLean` file.
   Narrow the `Proofs/` exemption in the header rule to real proof-only files. Add the missing
   specialised v2.1 wrappers and `v2_allows_negZero_negO` to `audit_required.txt`.
4. **Infinity clause (S13).** Draft v2.2 beside v2.1, as a new PROPOSED file, stating the ∞ sign
   whenever opposite-sign overflow is impossible. Astra's case is `o = +0`,
   `x = [+∞, maxFinite, −1, +0]`. Prove its model level if you can, time-boxed to 3 agent-hours.
   Otherwise state the exact open proof obligation in §7. Do not change v2.1.
5. **Evidence and report accuracy (B12, S14, S15, notes).**
   - Fix the four false TRUSTED.md claims in B12. Separate three kinds of evidence: instruction
     cosim, dispatch probes, and whole-kernel conformance.
   - Fix every stale passage in S14 and in Fable's notes:
     - the audit counts (2,287 theorems plus 861 other declarations; four fixtures);
     - the missing T-11 row in §2;
     - the two-witness limit for T-10;
     - the wheel sha chain no longer being open;
     - the decision numbering;
     - `contract_v2.md` root imports and the certificate location;
     - `sve_spike.md` on `Chain.lean`;
     - "believed", not "true", for the unproved ∞ clause;
     - the "every path meets zero" comment, which should say "at least one zero node";
     - the §10 runs.
   - Correct the Rattle section (S15):
     - Rattle's NaN results are not bit-exact;
     - its termination claims depend on its resource and ray-tracer conditions;
     - our flagship binary T1 is a **target**, not a result.
   - Extend the lint to multiline and Unicode axiom declarations.
6. **Owner decisions, §7.** Apply both reviews' corrections:
   - Decision 2: delete option (c). A disproved bound is not an option.
   - Decision 3: add the third option (an entry hypothesis that x30₀ is not executable, with
     first-return as a corollary; port the vendor's `steps_to_stepsUntil_subroutineStop`). List
     first-return, execution confinement and actual `ret` as separate sub-decisions, with an LR-entry
     policy.
   - Move the FPSR mask from decision 1 to decisions 4 and 5.
   - Mark T-11 as new this round.
   - Add the two questions from `contract_v2.md:257-270`: excluding IOC/OFC on admissible inputs, and
     stating the 48-bit input bound directly.
   - Classify `VSumT1` and `SveTailBlock` as evidence or as statements to approve.
   - Add the v2.2 ∞ choice.
   - Remove the claim that all fixable work is done, unless it is then true.

   Keep each decision with its options and the recommendations of both reviews.
7. **Close.**
   - Green CI on the head commit.
   - Log costs in `LOG.md`.
   - No self-review.
   - Stop. Do not start Phase 2.
