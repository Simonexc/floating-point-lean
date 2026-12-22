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
- **Freezing under `approved/cp2`.** This needs a temporary edit of ruleset 30173553, which takes the owner's explicit instruction. It has not been given yet. Until the ref exists, CI enforces only `approved/cp1`, so nothing in CI stops a change to this statement.
