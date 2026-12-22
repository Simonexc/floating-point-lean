# Owner decisions at Checkpoint 1

**Date:** 2026-12-22.

**Owner's words:** "approve all recommendations". This was the reply to the orchestrator's summary of
`reports/phase1.md` §7 (the list consolidated after round 4, at `f093cce`). Round 5 (`tasks/CP1_FIXES_R5.md`) changed
only gates and wording; it did not change any option.

"The recommendation" means the one that the two independent reviews and the agent all gave. They agreed on every
decision except where noted below.

| § | Decision | Approved choice |
|---|---|---|
| 1 | Model-level contract | **v2.2** (`TorchSumContractV2_2`, in `Kernels/TorchSum/SpecV2_2.lean`), with its proved sufficient condition for the sign of ∞. |
| 1a | Stronger ∞ coverage | v2.2's coverage is **accepted for CP1**. The stronger clause is revisited only if a consumer needs it. |
| 2 | Accuracy budget | **Freeze `refDepthD`** (= `depthD`; 461 at n = 2^31). |
| 3a | First return | **(i) now:** the eventual-outcome semantics is a stated residual (T-4). **(iii) in Phase 2:** first return as a corollary. The LR-entry policy is "`x30₀` not executable at entry", with executable-image coverage, image well-formedness, `ElfCodeLoaded` and no `svc`/`msr tpidr` as entry hypotheses. |
| 3b | Execution confinement | Accepted as a **residual**, written into every claim. |
| 3c | Return by an actual `ret` | Accepted as a **residual**, written into every claim. |
| 4 | Binary-level statements | **Not approved yet.** They are the Phase 2 target, in the v2.2 shape: general `o`; `4 ≤ n < 2^61`; `row_sum` (n < 4) as separate work; the `n ≤ 2^46` necessary bound. |
| 4a | 48-bit input bound | **Kept derived** from the judgment's hypothesis. |
| 5 | FPSR policy | **Approved.** The versioned T1 states the exact OR of the flags. The contract states only "these bits may be set, nothing cleared", with mask **`0x15`** (`IOC\|OFC\|IXC`). |
| 5a | IOC/OFC on admissible inputs | **Deferred.** |
| 6 | Trusted rows | **Approved:** T-3, T-4 (under decision 3), T-5 (spike objects), T-7, T-8, and **T-11** (its round-4 condition is met). **Still proposed:** T-6a–f, T-9, T-10. **6a:** the Checkpoint 0 ISA/IEEE baseline (T-2) is confirmed. |
| 7 | T1 route | **Segment-and-glue** over `StepExt`, after the two spikes. The vendor is not forked. |
| 8 | Phase 2 budget | **Fund the two de-risking spikes only**, then re-estimate. See below. |
| 9 | Scope hypotheses | **Approved:** the pinned wheel; a single thread; contiguous float32; FPCR = 0; SVE enabled, non-streaming, VL = 128, with a separate DEFAULT judgment; n < 4 outside the binary claim. |
| 10 | Skeleton | **Approved:** v2 (`SkeletonSumTrustedV2`, power form, with γ as a corollary). `SumT1Trusted` is retained. |
| 11 | Other statements | **Approved:** the bridge (`SpecFAdd32`, `SpecVector`), T2 (`SumTree`, `SpecSumTree`), `Schedule.lean` as the versioned L1 model, `CertificateV2.lean` and `StatementInputs.lean`. |
| 11a | `VSumT1`, `SveTailBlock` | **Evidence**, not approved statements. The same applies to the newly headed spike and supporting files. **Not approved** (superseded, or evidence only): the v1 contract and skeleton, and the ProofLib-form spike statements. |
| 12 | CI model-binding policy | **Accepted as implemented**, with the marker pattern `ci-results/model-full-ok-*` **protected** (see below). |
| 13 | Statement gate | **One protection policy** covers `main`, the marker pattern and a protected approved-statements ref. The owner controls the ref; the agent implements the comparator. |

## The two funded spikes (decision 8)

From `reports/phase1.md` §6.1:

1. **Unrolled loop body.** One unrolled 8-accumulator body proved as a single ProofLib segment. Record the time and
   peak RSS.
2. **Cascade step.** One cascade promotion step proved against `Schedule.addRows`.

After both spikes, re-estimate Phase 2 and stop for the owner.

## Ref protection (decisions 12 and 13)

The orchestrator set up these GitHub repository rulesets on 2026-12-22:
- **`main: no force-push or deletion`** (id 30173550) on `refs/heads/main`. It has no bypass.
- **`approved statements: owner only`** (id 30173553) on `refs/heads/approved/**`. Creation, update, deletion and
  force-push are all blocked, with a bypass for the repository admin role only. The VM's deploy key cannot move
  these refs.

**Markers.** A ruleset for `ci-results/model-full-ok-*` with a bypass for GitHub Actions only was **rejected by
GitHub**: "Actor GitHub Actions integration must be part of the ruleset source or owner organization". This is a
user-owned repository, not an organisation. Every bypass that is available (deploy keys, the admin role) would either
let the VM's deploy key through or block CI's own `GITHUB_TOKEN`.

The marker is therefore moved off git refs, to a record that a `git push` cannot create. The CI run that passed the
full regeneration uploads a workflow-run artifact, and `model-deps` reads it through the Actions API. This is done in
`tasks/CP1_APPLY_DECISIONS.md` (item 3a).

**Residual.** Anyone who can edit `.github/workflows/ci.yml` controls what CI's token does. Marker trust is therefore
bounded by review of workflow changes, as for every CI gate. `ci.yml` is a model dependency, so changing it forces a
full regeneration.
  The orchestrator creates `approved/cp1` once the commit that applies these approvals (STATUS headers, TRUSTED.md
  rows) has been reviewed and merged into `main`. From then on, the statement gate compares approved statements
  against that ref.

## Classification questions resolved by the orchestrator (2026-12-22)

When it applied the record, the VM raised six questions (`736635f`). The orchestrator resolved them as below, from
the owner's approval and the record's intent. The owner may override any of them. Principle: approving a statement
approves its meaning, and so the definitions it is stated in terms of. Vocabulary used only by unapproved
binary-level statements (decision 4) stays changeable, so that the Phase 2 shapes can still change.

| # | Question | Resolution |
|---|---|---|
| 1 | `Spikes/Sum/SpecModel.lean` (`sumModel`, `sumFlags`, `sumStep`, `floatBytes`) | **Approved.** It is the vocabulary of the approved `SumT1Trusted` (decision 10). |
| 2 | `V2_2.astraX` | **Evidence.** It is an example input, not a statement. |
| 3 | `V2_1.fpsrExcMask`, `V2_1.FpsrPost` | **Proposed.** Decision 5 approves the *policy* (exact flags in T1, mask `0x15` in the contract), which binds the Phase 2 shape. The definitions belong to the binary vocabulary of decision 4. |
| 4 | `VL128`, `VisCodeAt` | **Proposed**, for the same reason. Decision 9 approves the scope as policy. |
| 5 | "Everything it is stated in terms of", applied to decisions 10 and 11 | **Confirmed.** |
| 6 | The ProofLib-form spikes | **Superseded**, as applied. |

The whole-file comparator would freeze the proposed declarations that share files with approved ones. Before
`approved/cp1` is created, the declarations that are not approved are therefore moved out of the mixed files
unchanged (`tasks/CP1_APPLY_DECISIONS_2.md`), so that every compared file is wholly approved.

## Ref protection as finally set up (2026-12-22)

- **`approved/cp1` is created.** It points at `1c547cf`, where every compared file is wholly approved. The
  `approved-statements` job in run 50969838100 passed against it after a re-run.
- **The admin bypass was removed.** The first version of the `approved/**` ruleset let the repository admin role
  bypass it, and a test showed that the VM's deploy key could then create and move `approved/*` refs. That bypass is
  removed: ruleset 30173553 now has **no bypass actor**. A retest from the VM was rejected both for creating
  `approved/vm-test2` and for deleting `approved/cp1` ("push declined due to repository rule violations"). The two
  test refs created before the fix were deleted.
- **Adding `approved/cpN` from now on.** The owner, or the orchestrator on the owner's explicit instruction, edits
  the ruleset through the repository settings or API, creates the ref and restores the ruleset. A deploy key cannot
  change repository settings.
- **`main`.** The ruleset forbids force-push and deletion, but not ordinary pushes. "The VM pushes only to
  `vm/work`" remains a working rule, not something the repository enforces: every exception GitHub allows here
  would also exempt the deploy key.
- **Old markers.** The `ci-results/model-full-ok-*` branches are no longer read (markers are now workflow
  artifacts). The four old ones are left in place.
