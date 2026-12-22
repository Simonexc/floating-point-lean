# Independent re-review of the integration-spike fixes (vm/work 123df11)

**PRESENT WITH CAVEATS**

Both previous blockers are fixed in `123df11`. I found no further false or unsatisfiable open field for the pinned binary. The remaining issues concern the estimate and documentation.

1. **Note — Output invariant fixed.** `Regions.lean:400–403,554–563`, `Judgment.lean:147–148,172`, `Compose.lean:75–77,96–105,156–179,291–310`.  
   `CutStore` no longer promises `OutIs`. The judgment derives `hout0` from the entry heap and supplies it to `core`. Every pre-store region uses `seqO`, preserving the word through `Keep` and `Disj.out`. Only `store` requires its initial value. The epilogue preserves the computed result. Both previous tail counterexamples are eliminated.

2. **Note — Aliasing fixed without strengthening the headline.** `Regions.lean:207–211,478–481`, `Judgment.lean:97–104,149–164`.  
   Every `Region` requires `Disj code E`. The judgment constructs it from heap separation, incompatible read-only/read-write cells and RX/RW permissions. Consequently, the frame push cannot corrupt the pointer array and the output store cannot corrupt saved registers. `skeleton` takes no additional disjointness hypothesis.

3. **Note — All 18 open fields survive adversarial review.** `Open.lean:23–91`, `Regions.lean:161–167,216–413`. Assembly references below are lines in `vis_float_SVE128.raw.s`.
   - `pro1`, `pro2`, `pro3`, `sideLp`, `sideSmallN`, `sideNoBlk` agree with the saves, constants, masks, zeroing and branch conditions (2–85, 300–330, 344–370). The bounds `m < 2^56`, `lp ≤ 14` justify signed comparisons and shifts.
   - `left1`, `left2`, `left3`, `leftLoop`, `sideNoLeft` agree with the L3 swap, `x21` restoration, spill layout, scratch-register exclusions and 128-byte row stride (166–200, 335–343).
   - `comb2`, `vtLoop`, `vtIdx`, `sideNoVt`, `fold`, `sveTail`, `store` agree with the register transitions, load bounds and exits (203–283, 333–334). `store` drops the overwritten control facts, and incrementing `x16` gives `x4 = 1`.
   
   No region relies on stale incoming NZCV. SP alignment, cumulative FPSR and `Keep.hi` are consistent throughout. Separate mapped ranges and zero-valued data provide compatible witnesses, with lengths 4, 8, 32, 96, 512, 544 and 16,777,248 exercising the different regimes.

4. **Note — `vtIdx` wraparound is correct.** `Regions.lean:151–166,385–391`, assembly 23–25, 238.  
   Write `d = q − 8m ∈ [0,7]`. When `d = 0` or `1`, masking `x5₀` gives `2^64 − 2`; adding `8m + 2` gives `8m` modulo `2^64`. Otherwise the result is `8m + 2⌊d/2⌋`. Both equal `iv`.

5. **Note — Genuine discharge and placement hypotheses.** `Small.lean:44–68,167–259,270–321`, `Open.lean:95–132`, `Shape.lean:37–38`, `Outer.lean:536–542`.  
   All three new proofs use instruction decoding and `StepReachesExt` stepping through `reach_base`. `regionFacts_of` installs them directly. `skeleton_open` assumes exactly 18 fields and `CodeWords`. I mechanically matched all 100 proved instruction words across nine ranges against the listing. Placement requires only sufficient length and little-endian word contents.

6. **Note — Operand order matches.** `Schedule.lean:109,175–182,205–242`, assembly 204–228, 234–245, 249–279.  
   Symbolic register tracing confirms all eight combine chains are `((L0 + L1) + L2) + L3`. Vector-tail adds are accumulator-first. Fold swaps only `(2,1)`. Horizontal reduction swaps precisely `[1,2,3,5,6,7]`, followed by `o + inner`. SVE accumulates active lanes in order from positive zero.

7. **Should-fix — Stale SVE cost justification.** `reports/phase2_estimate.md:267`, `Spikes/SveTail/Spec.lean:79–91`. `TailPre` requires neither incoming P0 nor FFR. `whilelo` establishes P0. Remove that justification from the estimate.

8. **Note — Estimate arithmetic passes.** `reports/phase2_estimate.md:245–293,324–342`. Exactly 269 open instructions remain, with no gaps or overlaps. Rows total 4.95–15 h, correctly rounded. Remaining flagship work is 17.5 h rounded to 18 h, range 11–28 h. The separate-line totals also reconcile. The statement is clearly classified **PROPOSED**.

Read-only review completed against `123df11`. Compilation was assumed from the supplied CI result.
