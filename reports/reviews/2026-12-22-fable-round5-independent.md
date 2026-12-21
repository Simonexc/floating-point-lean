# Round-5 review (independent, second reviewer): `8288da0..f093cce`

**Verdict: READY FOR OWNER.** No blocking agent-fixable item. Every round-4 blocker (B13–B15) was confirmed fixed by
executing the gates with injected faults. The reviewer does not think another fix round is worth it.

The other round-5 review rates one item (B16, unchecked `sort` exit status in `ci/model_deps_changed.sh:36`) as
blocking. This review lists the exit-0 variant of the same issue as note 2. The orchestrator scheduled a final
narrow round (`tasks/CP1_FIXES_R5.md`) for it.

## What was executed (scratch clone at `f093cce`)

- **Dependency queries.**
  - Exit 3 and empty output were injected into each query separately; all six cases gave `true`.
  - `git diff` exit 128, a failing `cat` and a failing `sort` also gave `true`.
- **Markers.** Mismatched, tag, prefixed, short-sha, empty and no-final-newline markers are all ignored. A valid marker
  gives `false`.
- **Imports.** `import\nLean` is parsed and `import «Lean».Data.Json` raises. No Lean-accepted form is dropped.
- **Enumeration.** Failing, partly failing and shortened `seq`, and a shortened or failing sample, all stop.
- **Wheel controls, against the real pinned wheel** (sha and library hash match):
  - all three controls reject the bad input with the expected diagnostics;
  - with `true` as the checker, all three report ACCEPTED (exit 1);
  - three regressions planted into the checker are each caught.
- **Trap decoder.** `.word`, `.inst`, no mnemonic, `<unknown>` and upper-case tokens are all undecodable. Missing output
  fails.
- **Axiom lint.** All round-4 escapes are rejected, each compiled with Lean 4.36. Two residuals are listed in note 1.
- **Statements gate.** Changes to the toolchain, the manifest, `bytes.sha256`, the gitlink, headers and exemptions all
  fail, as does an unpinned file.
- **Mask.** `IOC|OFC|IXC` = 21 (`0x15`); the v2 mask is 29 (`0x1D`).
- **∞ counterexample.** Exact arithmetic confirms `(1+u)^15·maxFinite ≥ 2^128−2^103`.
- **CI.**
  - Runs 50917829897, 50911538598 and 50896348953 are green.
  - Plant run 50906904484 is red as intended.
  - The `main` run of `f093cce` was in progress at review time.

## Resolution

All round-4 items and brief items 1–7 are RESOLVED. N11 is recorded as a known limit; the other review shows N11 was
a false alarm, since `getUsedConstants` visits `.proj`.

## Notes (all AGENT-FIXABLE, none blocking)

1. **Lint escapes** that remain:
   - `s!"{'"'}"` interpolation;
   - a quote inside a guillemet name, `«a"b»`.

   The audit is authoritative for `FPLean.*`. Recommendation: call the lint best-effort in §12.
2. **Enumeration is checked by count, not by set** (`check_model_binding.sh:86-90`). Likewise, a `sort` or query that
   truncates with exit 0 gives `false` (`model_deps_changed.sh:36`).
3. **Misleading message.** A hash mismatch prints "job enumeration failed; no chunk was run"
   (`check_model_binding.sh:107`).
4. **`must_fail`** in `ci/gate_fixtures/run.sh:8` accepts any nonzero exit.
5. **`ci.yml:110`** uses `== 'true'`; the fail-closed form is `!= 'false'`.
6. **Stale counts** at `phase1.md:25-28`. The head has 2,329 theorems, 81 types and 48 recorded files.
7. **The §7 file table** omits the five newly headed files and the hashed external pins.
8. **The binutils version row** is hard-coded; the apt package is unpinned (2.42-4ubuntu2.12 observed).
9. **"No addition can overflow downwards"** is argued, not proved (`ContractV2_2Scope.lean:8-10`).

## §7

The list is complete and accurate.

Small points:
- **3a(iii)** omits `ElfCodeLoaded`.
- **Decision 6.** The condition for approving T-11 is met.
- **Decisions 12 and 13.** `main` has no branch protection and the repo has no rulesets, so both ref classes are
  unprotected today.
- **Optional.** CI tools are unpinned: the elan installer from `master`, `actions/*@v4`, apt binutils and pip
  dependencies.

| § | Recommendation |
|---|---|
| 1 | v2.2; accept its coverage |
| 2 | Freeze `refDepthD` |
| 3 | 3a (i) now, (iii) as a Phase 2 corollary; 3b and 3c as residuals |
| 4 | Do not approve yet; target the v2.2 binary shape |
| 5 | Exact flags in T1, mask `0x15`; 5a: defer |
| 6 | Approve T-3, T-5, T-7, T-8, T-4 (with decision 3), and T-11 now; keep T-6a–f, T-9 and T-10 proposed |
| 7 | Segment-and-glue after the spikes |
| 8 | Fund the two spikes only |
| 9 | Approve |
| 10 | Approve; retain `SumT1Trusted` |
| 11 | Approve; 11a: evidence |
| 12 | Protect `ci-results/model-full-ok-*` with a ruleset |
| 13 | One protection policy covering the statement ref, the markers and `main` |
