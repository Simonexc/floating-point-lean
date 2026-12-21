# Task brief: Checkpoint 1 corrections, round 4 (VM session)

Written 2026-12-21 by the orchestrating session, as the next round of the owner's fix/review loop.
Round 3 is merged into `main` at `8288da0`.

## The round-4 reviews

- **`reports/reviews/2026-12-21-astra-round4.md`: ANOTHER FIX ROUND.**
  - Blockers B13–B15.
  - Should-fix items.
  - Notes.
  - A §7 review.
- **`reports/reviews/2026-12-21-fable-round4-independent.md`: READY FOR OWNER.**
  - Should-fix N1–N2.
  - Notes N3–N11.
  - Two §7 additions.

The orchestrator confirmed two blockers independently:
- **B14.** `neg` in `ci/arm/torch_sum_conformance.sh` runs its label as the command.
- **B15.1.** The vendor flags `IOC | OFC | IXC` sum to `0x15`, not `0x19`.

This round is short: only gate defects and text. No proof work is needed. Read both reviews in full.

All earlier rules apply:
- no co-author lines;
- no reviewer names in commit messages;
- push only to `vm/work`;
- statements stay PROPOSED;
- never edit the meaning of an existing statement.

Start by fast-forwarding `vm/work` to `origin/main`.

## Items

1. **Model-binding selection fails closed (B13).**
   - **Dependency queries.** In `ci/model_deps_changed.sh`, propagate the exit status of every dependency query
     separately. Do not use `x=$(cmd) || …` patterns that hide a failure, and do not rely on length heuristics.
   - **Imports.** `ci/model_hash.py` must handle bare-newline imports (`import\nLean`). Fail on `«` or any
     non-ASCII character in an import header (N4), or switch to Lean-derived imports or a conservative
     source superset.
   - **Job enumeration.** `ci/check_model_binding.sh` must fail if enumeration fails. Check each shard's
     job count against an independently computed expected count, not against the list itself.
   - **Fixtures.** Add one for each escape the review reproduced: a single failing query, a bare-newline
     import, and a shortened enumeration.
2. **Wheel negative controls (B14).**
   - Fix `neg`: save the label, `shift`, then run the checker.
   - Require the expected failure diagnostic, not just a nonzero exit.
   - Prove the controls are not vacuous with a fixture in which the "checker" is `true`. It must be
     reported as accepted, which is a FAIL.
   - Correct `TRUSTED.md:22,74` and `gate_selftest.txt` where they relied on the vacuous controls.
3. **Contract descriptions (B15, N2).**
   - **FPSR mask.** The mask is `0x15` (`IOC|OFC|IXC`). Correct it in `reports/phase1.md`,
     `contract_v2.md`, and the docstrings of `SpecV2_1.lean`/`SpecV2_2.lean`. Keep the proved
     definitions unchanged; they use the named flags.
     - Check whether any hashed statement or definition uses the literal `0x19`. If one does, report
       it rather than silently changing its meaning.
   - **∞ scope.** Describe the v2.2 ∞ clause as what it is: a proved **sufficient** condition (the
     budget test). Give the review's counterexample (`o = +0`, `x = [+∞, −maxFinite, +0, +0]`), where
     opposite-sign overflow is impossible but v2.2 still allows −∞. A stronger requirement is a
     separate owner choice in decision 1.
   - **Variant scope.** Replace "every variant" with "every Neon-family variant (including
     `neonWheel`)", and note the nonempty-call condition for general `o`.
4. **Should-fix items, all AGENT-FIXABLE.**
   - **Trap decoder.** `aarch64_words.py` must reject missing decodes and data directives
     (`.word/.long/.byte/.inst`), and a matching word with no mnemonic. Add fixtures.
   - **Axiom lint.** Catch `axiom«x y»` and `axiom«foo»` (no whitespace), and axioms after raw strings
     (`r#"…"#`) and the char literal `'\"'`. Add fixtures.
   - **STATUS headers.** Add STATUS headers to the five unheaded files in `ci/pinned_files.txt`, or move
     their definitions. Hash the meaning-bearing external pins: the vendor gitlink,
     `lake-manifest.json`, `lean-toolchain` and `kernels/torch_sum/wheel/bytes.sha256` (N5).
   - **Marker refs.** Validate that a `ci-results/model-full-ok-<sha>` marker points at the expected
     target. Document who can create these refs. Protecting them is an owner decision; see item 6.
5. **Text (N1, N6, N7, N9, N10, other review notes).**
   - Delete the false "Not yet wired in" paragraph in `contract_v2.md`.
   - Fix the stale comment at `check_model_binding.sh:14-16`.
   - Correct the §5 cross-references at `phase1.md:278,287`.
   - Swap the transposed R3-2/R3-3 labels at `phase1.md:499,501`.
   - Correct the root-path comment at `SpecialV2_1.lean:11-12` and `contract_v2.md:307-308`.
   - Rattle:
     - remove the present-tense flagship verification language at `novelty.md:239,248-258`;
     - state the ray tracer's termination condition: no locks held by the caller.
   - Add the torch wheel URL and shas and the binutils version to `VERSIONS.md`.
   - Add the `8288da0` runs to the §11 runs table.
6. **§7 corrections.**
   - **Mask.** Correct it to `0x15` wherever it appears.
   - **Decision 1.** Separate "approve v2.2 with its proved sufficient condition" from "require stronger
     ∞ coverage later".
   - **Decision 3a(iii).** List the prerequisites of the vendor lemma: non-executable LR,
     executable-image coverage, well-formedness and preservation/confinement. Cite both
     `subroutine_ok_stepsUntil_of_sentinel_lr_proof` (`SpecAdequacyKit.lean:854`) and
     `NoSvcTrace.lean:2149`. An actual `ret` is a transition property; keep it as a separate
     sub-decision.
   - **Decisions 12/13.** Add one sentence on protecting the marker ref pattern.
   - **Decision 14.** Drop it, since it needs no decision.
   - Update both reviews' recommendations per decision.
7. **Gate self-test and close.**
   - One plant commit, then its revert. Plant one failure for each gate changed in items 1, 2 and 4.
     Record the result as in round 3.
   - Green CI on the head commit.
   - Log costs in `LOG.md`.
   - No self-review.
   - Stop. Do not start Phase 2.
