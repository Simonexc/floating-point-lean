# Independent review of the Phase 2 spikes and re-estimate (vm/work 4bcb076)

**Verdict: PRESENT WITH CAVEATS.** Both spike statements are faithful, and attempts to break them failed. The estimate's arithmetic and instruction counts are exact. Its 40 h upper end is not a bound, though: about 86% of the hours are still guessed. Nothing was built for this review; it relies on green CI.

## Checks that found no defect
- **Instruction words.** All 17 `bodyWords`, 44 `promWords` and 9 `zl1Words` match `vis_float_SVE128.raw.s` at 0x33dc530, 0x33dc580 and 0x33dc834.
- **FADD register fields.** All 32 FADD words were decoded by hand. Each has rd = rn = the accumulator, so the operation is `acc + source`, matching `SumTree.add` and `addVec`.
- **Register maps.** `accReg` and `l1Reg`..`l3Reg` match the loads and the folds. Together they partition V0..V31, so `PromPre` is satisfiable.
- **Branches and zeroing.** The branch sense matches `promote`. The 0x834 path zeroes exactly L1.
- **`x6`.** It equals (b+1)·2^lp at 0x5a0.
- **Postconditions.** All are exact equalities, FPSR included, and none is implied by another.
- **Byte order.** `rowData_of_ptsTo` derives `rowV` from the approved `floatBytes`.
- **Proof hygiene.** There is no sorry, axiom, native_decide, implemented_by, unsafe or opaque. The headline theorems have the advertised types, and the AxiomCheck files gate them.

## Findings
1. **should-fix: the range overstates certainty** (`reports/phase2_estimate.md:67,85`). Guessed terms are 15 of 17.5 h at the low end and 33 of 38.5 h at the high end. The upper end should read as unverified until the integration-skeleton spike has run.
2. **should-fix: the glue figure was measured only for a block that leaves memory unchanged.** The machinery measured so far assumes memory is unchanged. But the body clobbers V10, V11, V21 and V22, which hold L3[1], L2[3], L2[2] and L2[6]. Cascade correctness therefore depends on the unproved `stp q` spills and reloads (0x508/0x50c and 0x574/0x57c). The 0.1 h glue figure was measured only for a memory-preserving block, in the exit direction. There is also no `segment_then_loop` theorem, despite "both sides".
3. **should-fix: the leftover loop is not "same shape".** It uses another accumulator permutation and other scratch registers, and its bound is in x8. Before it, a v10/v28 swap means `l3Reg` no longer holds. The hard-wired `accReg`, `bodyWrites`, `iCmp` and `bodyWords` need parametrising.
4. **note: "everything else unchanged" overstates the frame.** Only `vlLen` is framed: P0–P15, FFR and the high Z bits are not. This will matter when composing with the SVE tail.
5. **note: cost terms are missing.** There is no line for review and fix rounds (Phase 1 needed five), for statement approval, or for deriving x20, x11 and i < 2^64 from the prologue.
6. **note: LOG times do not match the commit timestamps.** The session ran for 40 min, but the logged items sum to 0.95 h. Read the times as ±50%.
7. **note: the region map and sums are verified.**
8. **note: CI has two gaps.** The new theorems are not in `ci/audit_required.txt`, and there is no machine-checked non-vacuity witness for `BodyPre` or `PromPre`.
9. **note: some files mix statements and proofs.** `Body/Loop.lean`, `Body/Glue.lean` and `Cascade/Model.lean` contain both statement-shaped definitions and proofs (PLAN §2.1).
10. **note: the route check is sound.** "0 h FADD crossings" follows from the proofs.
