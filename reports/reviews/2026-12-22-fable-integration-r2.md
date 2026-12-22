# Independent re-review of the integration-spike fixes (vm/work 123df11)

**Verdict: READY TO PRESENT.** There is no blocker and no false field, only three text nits. This review read 123df11 against a818b2e and built nothing.

1. **Blocker (a) is fixed.** `CutStore` no longer carries `OutIs`. `hout0` is passed to `core` (`Judgment.lean:172`), and `seqO` carries it through every region before the store, using `outIs_keep` and `Disj.out`. Only `store` takes `OutIs E s.mem E.o` in its entry predicate.
2. **Blocker (b) is fixed.** `Region` takes `Disj code E`. The disjointness is derived inside `skeleton` (`Judgment.lean:156-164`) and is not a hypothesis of `skeleton` or `skeleton_open`.
3. **All 18 open fields were traced instruction by instruction against the `.raw.s`, and none is false.**
   - Traced in depth: `comb2`, `fold`, `store`, `sveTail`, `vtLoop`/`vtIdx` (the wraparound claim holds) and `pro1`.
   - Checked more briefly: the remaining fields.
   - Cross-cutting checks:
     - every conditional branch shares a region with its compare;
     - no region writes x22–x28, and only `pro1` changes sp;
     - every precondition has concrete witnesses.
4. **The three new proofs are real.** `noTail_field`, `epi_field` and `comb1_field` (`Small.lean`) are proofs over `StepExt`. They are plugged into `regionFacts_of` and gated by AxiomCheck. `RegionFactsOpen` has exactly 18 fields, and `skeleton_open` takes only it and `CodeWords`. `CodeWords` constrains bytes only, but it is still a hypothesis: nothing ties `code` to the pinned image yet.
5. **The model's operand order matches the code.** This covers `hsum` (swapped columns [1,2,3,5,6,7]), `fold` (one swap at (2,1)), `combine` (accumulator first), `vecTail` and `fadda`.
6. **The §8 arithmetic is consistent:** 269 open instructions + 100 proved = 369. The flagship's remaining work is 18 h (11–28 h), or 38 h (25–56 h) with the separate lines, and the statement is marked PROPOSED.
7. **should-fix:** §8.2 still gives the figures from before the fixes (3,054 lines in 12 files; 89 of 369 instructions).
8. **note:** §8.4 says 0.95 h and §8.2 says 0.92 h; say which time each measures.
9. **note:** the original spike's entry in LOG.md lacks the PROPOSED label.
10. **Limits:** the SVE instructions were checked against Arm semantics, not against the repo's Lean SVE model. `ModelFlags` and `ModelValue` were not re-read.
