# Task brief: apply the Checkpoint 1 owner decisions (VM session)

Written 2026-12-22 by the orchestrating session. On 2026-12-22 the owner approved every recommendation of the
Checkpoint 1 decision list. The record is `reports/decisions/2026-12-22-checkpoint1.md`; read it first and in
full. This brief turns that record into repository state. It does **no** Phase 2 proof work. The two funded spikes
come in a separate brief once this one has been reviewed.

All rules apply (PLAN.md §2, tasks/PHASE0_1.md §1):
- no co-author lines or AI mentions in commits;
- no reviewer names in commit messages;
- push only to `vm/work`;
- never change the meaning of any statement. This brief changes **status**, not content.

Start by fast-forwarding `vm/work` to `origin/main`.

## Items

1. **Approval manifest.** Create `ci/approved_statements.txt`, listing every approved declaration by fully
   qualified name, grouped by decision number. Take the list from the record:
   - decision 1: the v2.2 model contract and everything it is stated in terms of;
   - decision 2: `refDepthD` and its closure;
   - decision 6: the trusted definitions of T-3 and T-8;
   - decision 10: skeleton v2 and `SumT1Trusted`;
   - decision 11: bridge, T2, schedule, certificate, `StatementInputs`.

   Not approved:
   - binary-level statements (decision 4);
   - evidence (decision 11a);
   - superseded statements (v1 contract, v1 skeleton, ProofLib-form spikes).

   Where a declaration's status is unclear from the record, leave it out. Then list it in your summary as a
   question for the owner. Do not guess.
2. **STATUS headers.** Change only the first line of each statement file. Use:
   - `-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)` when every declaration in the
     file is approved;
   - `-- STATUS: PARTLY APPROVED (CP1; approved declarations in ci/approved_statements.txt)` for mixed files;
   - `-- STATUS: EVIDENCE (not an approved statement)` for evidence files;
   - `-- STATUS: SUPERSEDED (by …)` for superseded files;
   - `-- STATUS: PROPOSED (not approved)` for the remaining proposed files (the binary-level targets).

   Update `ci/check_statements.sh` to accept exactly these forms. Show that only first lines changed:
   - `git diff -U0` of every `.lean` file touches line 1 only;
   - `ci/required_types.sha256` is byte-identical.
3. **Comparator** (decision 13). Add `ci/check_approved.sh` and a **separate** CI job, `approved-statements`,
   so that its failure does not stop other jobs. It must:
   - fetch `refs/heads/approved/cp1` from origin, and fail if the ref is missing or the fetch fails;
   - read the list of approved files **from the ref's copy** of `ci/approved_statements.txt` (and the files
     it implies), never from HEAD, so a HEAD edit cannot shrink the list;
   - fail if any of those files, or the approved declarations' lines in `ci/required_types.sha256`, differ
     between the ref and HEAD;
   - fail closed on every error. Add fixtures:
     - missing ref;
     - a changed approved file;
     - a manifest shrunk at HEAD;
     - a fetch failure.

   Changing an approved statement from now on needs a new owner-created `approved/cpN` ref. Say so in
   the script header and in `OPERATING_PLAN.md`.
   - **Bootstrapping.** The ref does not exist yet. The orchestrator creates `approved/cp1` after
     reviewing your commit, so on your push the `approved-statements` job **fails for the missing ref
     only**. That is expected; every other job must be green.
3a. **Full-regeneration markers off git refs** (decision 12).
   - **Why.** GitHub rejected a ruleset that would limit `ci-results/model-full-ok-*` to GitHub Actions on
     this user-owned repo (see the record), so anyone with push access, including this VM's deploy key, can
     still create such a branch.
   - **Change.** Replace the marker branches with a record only a workflow run can create:
     - the `model-full-mark` job uploads an artifact named `model-full-ok-<sha>`;
     - `model-deps` lists the artifacts through the Actions API (`GET /repos/{owner}/{repo}/actions/artifacts`,
       paginated, with the job's `GITHUB_TOKEN`, `actions: read`). It accepts a commit only if:
       - the artifact name's sha equals `workflow_run.head_sha`;
       - the artifact came from a run of this repository's `ci.yml`;
       - the artifact is not expired.
     - Drop `contents: write` from `model-full-mark` if nothing else needs it.
   - **Failure.** Any API error, an empty list, or a mismatch means full regeneration (fail closed). Add
     fixtures for each.
   - **Old branches.** Stop reading `ci-results/model-full-ok-*` branches. Leave the existing ones in place;
     the orchestrator decides about deleting them.
   - **Docs.** Document the residual in `TRUSTED.md` or `phase1.md`: whoever can edit `ci.yml` controls what
     the CI token does.
   - **Expected cost.** Because `ci.yml` changes, your push runs a full regeneration. Its `model-full-mark`
     job must then upload the first artifact; check that it did.
4. **TRUSTED.md.**
   - Mark these rows APPROVED (CP1) with a link to the record: T-3, T-4 (under decision 3), T-5 (spike
     objects), T-7, T-8, T-11.
   - Mark T-2 / 6a as confirmed.
   - T-6a–f, T-9 and T-10 stay PROPOSED.
   - Keep the tested/untested table accurate.
5. **Claim qualifiers** (decisions 3a, 3b, 3c).
   - Write one standard paragraph stating the accepted residuals:
     - the eventual-outcome judgment (not first return);
     - no execution confinement;
     - no proof that an actual `ret` ran.
   - Put it in `TRUSTED.md` and refer to it from every place that states a result: README, `reports/phase1.md`
     §1, `contract_v2.md`.
   - Record the Phase 2 first-return target (3a(iii)) with its entry hypotheses as listed in the record.
6. **Reports.**
   - Mark `reports/phase1.md` §7 as decided, linking the record, and keep the options for history.
   - Add a short "Decisions applied" section.
   - In `LOG.md`, record this pass and its CI runs and costs.
7. **Close.**
   - Push to `vm/work`.
   - Wait for CI. Every job except `approved-statements` must be green, and that job must fail **only** for
     the missing ref; check its log.
   - Stop and summarise:
     - the approved list;
     - any statuses you were unsure of;
     - the commit the orchestrator should point `approved/cp1` at.

   Do not start the spikes.
