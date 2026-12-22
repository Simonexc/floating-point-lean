# Checkpoint 2: flagship T1 statement approved, Phase 2 funded (2026-12-22)

**Question put to the owner:** "Do you approve `VisT1V2_SVE128` as written and fund Phase 2 proper (about 18 h), or approve it without funding Phase 2 yet?"
**Owner's answer:** "Approve and fund".
**What the owner had in front of them:** `reports/statement_review_T1V2_SVE128.md` at c50e2c4 (its meaning, hypotheses and limits) and `reports/phase2_estimate.md` §8.

## Decided

| # | Item | Decision |
|---|---|---|
| 1 | `VisT1V2_SVE128` (`lean/FPLean/Kernels/TorchSum/T1V2.lean`) | **Approved as written.** By the closure rule of Checkpoint 1 this includes the definitions it is stated in terms of: `VisT1V2With`, `visT1PostV2`, `innerTree`, `accSum`, `accFlags`, `V2.visSpec`, `V2.visPre`, `V2.visPost`, `V2.VisCodeAt`, `V2.VL128`, `V2.visStackSVE128`, `V2.visMaxN`, `V2.floatBytes`. `VL128` and `VisCodeAt` were held as proposed at Checkpoint 1 (resolution 4) only because no binary statement was approved. |
| 2 | Phase 2 proper | **Funded** at the presented estimate: about 18 h (11–28 h) for the flagship. |

## Orchestrator's reading, not separate owner decisions

- **How `code` is fixed.** The review recommended proving the code-word facts on the pinned bytes instead of assuming them. That adds no hypothesis, so Phase 2 does it.
- **Budget stop.** 28 h, the top of the presented range, is treated as the limit. Going past it needs a new owner decision.

## Not decided

- `VisT1V2_DEFAULT`, the binary contracts (`VisContract*`), `fpsrExcMask` and `FpsrPost` stay **proposed**.
- `row_sum` (n < 4): verify it or trust T-6f. Neither is funded or approved.
- The first-return corollary: not funded, and its statement is not yet proposed.
- Trusted rows T-6a–f, T-9 and T-10 stay proposed.

## Frozen under `approved/cp2` (2026-12-22)

**Owner's instruction:** "Yes, create cp2", in answer to "May I make that brief ruleset edit to create `approved/cp2` once the commit passes my review".

- **Commit:** `928e96d55c6ae0ad8e7ded447262aeb5559e6e63`. CI run 51106406073 passed on it (lean, approved-statements against `approved/cp1`, model-deps, arm-cosim).
- **Review.** The statement's whole closure, 3,925 constants with library and CPU-model ones included, was elaborated before the move (8ab5b32) and after it. Every type and value hash is the same. No Checkpoint 1 entry was dropped.
- **One definition was missing from the list in decision 1:** `SumTree.flags`, the OR of the exception flags of a tree's additions. `accFlags` is defined by it, so the closure rule covers it. The review the owner read describes its effect.
- **Ruleset 30173553.** Only `refs/heads/approved/cp2` was exempted while the ref was created. The ruleset was then restored and compared equal to the saved original (no bypass actor, no exemption).
- **Lock tests from the VM's deploy key, all rejected:** force-moving and deleting `approved/cp2`, deleting `approved/cp1`, creating `approved/vm-test3`.
- **CI** now compares with `approved/cp2`.

## Mistakes in the review the owner read (found 2026-12-22, after approval)

`reports/statement_review_T1V2_SVE128.md` at c50e2c4, and the chat summary of it, described the statement wrongly in four places; the corrected file lists them. The most important: T1 implies the binary contract v2.2, whose statement is **proposed**, not approved. Only the model-level contract v2.2 is approved. The Lean statement that was approved is unchanged. The owner is told of these mistakes together with the Phase 2 result.
