# Task brief: Checkpoint 1 corrections, round 5 (final narrow round, VM session)

Written 2026-12-22 by the orchestrating session, as the last round of the owner's fix/review loop before the owner
decisions. Round 4 is merged into `main` at `f093cce`.

## The round-5 reviews

- **`reports/reviews/2026-12-22-astra-round5.md`: ANOTHER FIX ROUND.**
  - Blocker: B16 only.
  - Should-fix items.
  - Notes.
- **`reports/reviews/2026-12-22-fable-round5-independent.md`: READY FOR OWNER.**
  - Notes 1–9.

Both reviewers say the loop should end after B16. Keep this round small: no proof work, no new gates beyond what is
listed. The orchestrator will check the result directly rather than run another full review round.

All earlier rules apply:
- no co-author lines;
- no reviewer names in commit messages;
- push only to `vm/work`;
- statements stay PROPOSED;
- never edit the meaning of an existing statement.

Start by fast-forwarding `vm/work` to `origin/main`.

## Items

1. **B16: dependency list fails closed.**
   - Replace `mapfile -t files < <(sort -u "$tmp")` in `ci/model_deps_changed.sh` with a form whose every
     exit status is checked. For example, read `$tmp` directly with a checked `mapfile`; duplicate paths are
     harmless.
   - Check that the number of entries read equals the number of lines in `$tmp`.
   - Add a gate fixture with a `sort` or reader that emits partial output and exits nonzero. Add a second
     where it truncates with exit 0, if your fix removes `sort`, so that case is covered too.
2. **Enumeration checked by set** (should-fix in one review, note 2 in the other).
   - In `ci/check_model_binding.sh`, check that each shard's chunk list equals the expected arithmetic
     progression: correct members, no duplicates, nothing missing.
   - Give a hash mismatch its own message, not "job enumeration failed" (note 3).
   - Add one fixture: a duplicate plus a drop, with the right count.
3. **Fixture diagnostics.** `must_fail` in `ci/gate_fixtures/run.sh` must check the expected diagnostic for
   each fixture, as the wheel controls now do. Use `!= 'false'` at `ci.yml:110` (note 5).
4. **Text.**
   - **Lint.** State in §12 that the axiom lint is best-effort lexical defence for `tests/` and `ci/*.lean`,
     and that the audit is authoritative for `FPLean.*`. List the known residual escapes (`s!"{'"'}"`,
     `«a"b»`, `def «"» := 0`). Do not patch the lexer further.
   - **N11.** Retract it: `Expr.getUsedConstants` visits `.proj` (`Lean/Util/FoldConsts.lean`). Remove the
     limitation from §12 and `LOG.md`.
   - **Counts.** Refresh the stale counts at `phase1.md:25-28` and `:564-565` (2,329 theorems, 81 headline
     types, 48 recorded files), and the wording at `TRUSTED.md:22`.
   - **Decision 3a(iii).** Add `ElfCodeLoaded img s0.mem`, `Returned` and an existing `Steps` run as
     prerequisites. Note that `VisCodeAt` alone does not establish full ELF loading.
   - **Decision 11.** Classify the five newly headed files and the hashed external pins.
   - **Decisions 12/13.** Note that `main` currently has no branch protection and the repo has no rulesets.
     Mention the unpinned CI tools (elan installer, `actions/*@v4`, apt binutils, pip deps) as something
     the owner may accept explicitly.
   - **Decision 6.** Note that T-11's round-4 condition is now met.
   - **`ContractV2_2Scope.lean:8-10`.** Say "argued, not proved" or prove it; arguing is fine.
5. **Close.**
   - No plant commit this round. Item 1 adds its regression fixture, which runs on every push.
   - Green CI on the head commit.
   - Log costs in `LOG.md`.
   - Add the `f093cce` runs to §11.
   - No self-review.
   - Stop. Do not start Phase 2.
