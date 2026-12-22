# Task brief: apply the Checkpoint 1 decisions, part 2 (VM session)

Written 2026-12-22 by the orchestrating session after reviewing `736635f`. Part 1 is merged into `main`. Read the new
section "Classification questions resolved by the orchestrator" at the end of
`reports/decisions/2026-12-22-checkpoint1.md`. All rules apply. Fast-forward `vm/work` to `origin/main` first.

## Items

1. **Statuses.** Apply resolutions 1–6 to `ci/approved_statements.txt` and the STATUS headers:
   - `Spikes/Sum/SpecModel.lean` is approved;
   - `astraX` is evidence;
   - `fpsrExcMask`, `FpsrPost`, `VL128` and `VisCodeAt` stay proposed.

   Recompute the manifest's closure in Lean, as before.
2. **Split the mixed files.** For `SpecV2`, `SpecV2_1`, `SpecV2_2`, `Skeleton/SpecReal`, `Skeleton/SpecTrusted`, and
   any file that item 1 makes mixed:
   - Move every declaration that is not approved into a separate file (e.g. `SpecV2Binary.lean`), unchanged:
     the same names, namespaces and bodies. Give each new file the right STATUS header.
   - When done, every file the comparator compares holds only approved declarations. That makes the compared files
     APPROVED, not PARTLY APPROVED; drop that header form if nothing uses it any more.
   - Show that meaning is unchanged:
     - `ci/required_types.sha256` is byte-identical;
     - the audit is green;
     - each moved declaration's printed type is equal before and after. Hash the moved definitions' values too:
       record a before/after table in the commit or `LOG.md`.
   - Update `ci/statements.sha256`, `ci/pinned_files.txt`, imports, the model hashes (if their source sets
     change) and any docs that name the old files.
3. **Comparator.** Keep it whole-file, now over wholly-approved files only. Add a check that fails if a
   compared file contains a declaration that is not in the approved manifest. This keeps future mixing from
   silently freezing proposed work.
4. **Close.**
   - Push to `vm/work`.
   - CI must be green except `approved-statements`, which fails only for the missing ref.
   - Stop and report:
     - the commit to point `approved/cp1` at;
     - the final counts.

   Do not start the spikes.
