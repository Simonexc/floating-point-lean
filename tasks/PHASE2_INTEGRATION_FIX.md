# Integration-skeleton spike: fixes after independent review

**Inputs:** `reports/reviews/2026-12-22-astra-integration.md` and `reports/reviews/2026-12-22-fable-integration.md`. Both reviews say **NOT READY**. As committed, `RegionFactsOpen code` contains false fields, so it cannot hold for the real binary and `skeleton_open` is vacuous there. The rest of the skeleton held up.

**Scope:** this repairs the funded spike's own result. Phase 2 proper is still **not** funded. The rules of `tasks/PHASE2_INTEGRATION_SPIKE.md` apply, and its brief line 5 has been corrected: `VisT1V2_SVE128` is **PROPOSED, not approved** (Checkpoint 1, decision 2). Time box: 2 h.

1. **Output word (blocker).** `sveTail` and `sideNoTail` promise `OutIs E t.mem E.o` from a precondition that says nothing about `*out`. Remove `OutIs` from `CutStore`, or from whichever cut predicates carry it. Thread the entry fact `hout0` (`Judgment.lean:146`, currently unused) through the composition with `outIs_keep` (`Compose.lean:83`), or carry it in every cut from the entry onwards. No open field may promise a memory fact that its own precondition and `Keep` do not imply.
2. **Aliasing (blocker).** Make `Disj code E` (or the parts that are needed) a hypothesis of `Region`, so that `pro1` (pointer array vs frame: the `stp` at 0x020 runs before the `ldp` at 0x038) and `store` (output vs frame: the `str` at 0x458) are true. `core` already has `Disj`, and the proved fields should need no change.
3. **Audit every open field for the same two classes.** For each of the 21 fields, check two things and record a one-line justification in the region table:
   - every memory or register fact in its postcondition follows from its precondition, `Keep` and what the instructions do;
   - every memory access in the region is safe under the precondition's disjointness.
4. **Non-vacuity spot checks (machine-checked).** Prove at least `sideNoTail` (2 instructions) and `epi` (7) as region lemmas over `StepExt`, and plug them into `regionFacts_of`. That moves them from open to proved and shows the restated interface can be met. If time allows, also prove `sveTail`'s register part, or any other small field.
5. **Operand order.** Check that the operand order (NaN payloads) of `combine`, `hsum` and `vecTail` in `Schedule` matches the code at `comb1`/`comb2`, `store` and `sveTail`. Record the result. If any of them mismatches, that is an S5 stop, because the model is part of the statement: stop and report.
6. **Text.**
   - `OuterWords` has six offsets, not three (`reports/phase2_estimate.md` §8).
   - Every mention of `VisT1V2_SVE128` in the report and module docs must say PROPOSED.
   - Re-cost the open fields from the pure stepping floor of 280 × 0.5–1.2 min = 2.3–5.6 h, plus the alias and restating work. Both reviews suggest about 6–16 h. Recompute the totals.
   - Fix the LOG timing: the 0.3 h cannot follow 10:53 when the commit is stamped 10:54:44.
7. **Close.** Rebuild, re-gate the AxiomCheck file and run the local gates. Push `vm/work`, wait for green CI including `approved-statements`, log costs and stop with a short summary: what changed, which fields are now proved, the new numbers and any owner decisions.
