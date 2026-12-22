# Independent review of the integration-skeleton spike (vm/work 3291a69)

**Verdict: NOT READY.** Two open region fields are false as stated, so `RegionFactsOpen code` cannot hold for the real binary and `skeleton_open` is vacuous there. The fix looks small, and the rest of the skeleton held up. This review read the files at 3291a69 and built nothing.

## Blockers
1. **`sveTail` and `sideNoTail` are false** (`Open.lean:85-91`; `CutStore` at `Regions.lean:355`).
   - Their postcondition `CutStore` includes `OutIs E t.mem E.o`.
   - Their precondition (`CutTail`, `MemOK`, `Valid`) says nothing about the contents of `*out`.
   - `Keep E false` keeps every byte outside the frame unchanged, and these regions write no memory. So if `*out ≠ E.o` at entry, no reachable state satisfies the postcondition.
   - `Judgment.lean:146` derives `hout0 : OutIs E s0.mem o` but never uses it. The composition gets `OutIs` only from these false postconditions.
   - Fix: thread `OutIs` from the entry through the composition (`outIs_keep`, `Compose.lean:83`) and drop it from the tail postconditions.
2. **`pro1` and `store` are false when `E` aliases memory**, because `Region` (`Regions.lean:413`) gives regions no disjointness facts.
   - `pro1`: with `dataP = spF`, the `stp x29,x30` at 0x020 overwrites the pointer array before the `ldp x14,x17,[x0]` at 0x038, which contradicts `Ctl.x14`.
   - `store`: with `outP` inside the frame, the `str s0,[x14]` at 0x458 corrupts a saved-register slot that `CutEpi.slots` requires unchanged.
   - Fix: make `Disj code E` a hypothesis of `Region`. `core` already has it.

## Checked and found true, given the fixes
`pro1`, `pro2`/`sideLp`, `pro3`, `left1`–`left3`, `leftLoop`, `comb2`, `vtLoop`, `vtIdx`, `fold`, the `sveTail` registers, `store` fall-through, `epi`, `sideSmallN`, `sideNoBlk` and `sideNoLeft` all match the `.raw.s`. Not checked: whether the operand order (NaN payloads) of `combine`, `hsum` and `vecTail` matches the `Schedule` definitions.

## Other findings
- **Shape rules are met:** posts are local, and no field mentions `VisT1V2*`, `visSpec` or the final result.
- **Coverage is exact:** 369 instructions, of which 280 are open.
- **The headline is genuine.** `skeleton` concludes the real `VisT1V2_SVE128`, but **that statement is PROPOSED, not approved** (header of `T1V2.lean`; not listed in `ci/approved_statements.txt`). `rmain_eq` and `gmain_eq` are proved. There is no sorry, axiom, native_decide, implemented_by, unsafe or opaque, and the AxiomCheck file gates the headlines.
- **should-fix: `OuterWords` has six offsets, not three.** It is a fair placement hypothesis, but nothing yet ties `code` to the pinned image.
- **The proved fields are genuine.** `body_field` and `prom_field` call `bodyLoop` and `promoteStep`. Stack writes are confined to the frame through `FrameOnly`.
- **should-fix: the estimate's low end is optimistic.** The pure stepping floor is 2.3–5.6 h. Restating the fields, alias side conditions and the operand-order check are not costed. Suggested range for the open fields: 6–16 h.
- **should-fix: LOG timing.** The 0.3 h logged for the report, gates and push cannot have come after 10:53, since that commit is stamped 10:54:44.
