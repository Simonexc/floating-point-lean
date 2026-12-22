# Phase 2 spikes: corrections to the re-estimate after independent review

**Inputs:** `reports/reviews/2026-12-22-astra-spikes.md` and `reports/reviews/2026-12-22-fable-spikes.md`. Both reviews say "present with caveats". Neither found a defect in the spike proofs or statements.
**Scope:** text only, in `reports/phase2_estimate.md` and `LOG.md`, plus the optional item 6. No approved file changes. Do not start the integration-skeleton spike: it needs the owner's go-ahead.

1. **Range wording (§3, §2 sum).** State that guessed terms make up about 15 of 17.5 h at the low end and 33 of 38.5 h at the high end. Present 26 h as the central figure, and describe the upper end as *unverified until the integration-skeleton spike*, not as a bound.
2. **Calibration (§2 "Calibration caveat").** Remove the "30–50×" ratio, which has no comparable baseline. Replace it with the like-for-like comparison: stepping extrapolated at the measured rate is about 0.6 h × 369/70 ≈ 3.2 h, against §6.1's 11 h floor (about 3.5×). Removing the crossings is a separate saving that comes from the architecture.
3. **Glue (§2 glue row, §4, §6, the Spike A summary).**
   - Qualify "glued to ProofLib on both sides". `Body/` proves only the exit direction (`loop_then_segment`) and the input-data link (`rowData_of_ptsTo`). It has no entry-side composition from a preceding ProofLib segment's exit invariant.
   - Say that the 0.1 h per boundary was measured for a block that writes no memory.
   - Name the stack dependency in §4. The body clobbers V10, V11, V21 and V22 (L3[1], L2[3], L2[2], L2[6]), so cascade correctness at code level depends on the unproved `stp q` spills at 0x508/0x50c and the reloads at 0x574/0x57c.
4. **Leftover loop (§2 stepping and loops rows).** It is not "same shape". The loop at 0x688–0x6c8 uses another chunk-to-accumulator permutation, other scratch registers (v11, v21, v28, v22) and the bound `x8`. The v10/v28 swap at 0x640–0x64c means `l3Reg` no longer holds. The final combine (0x6d8–0x738) writes to destinations other than its sources. `accReg`, `bodyWrites`, `iCmp` and `bodyWords` are hard-wired, so this region needs them parametrised or re-proved. Re-cost those rows accordingly; the measured rate still applies, but this is not reuse.
5. **Separate lines (§3).**
   - **First-return corollary.** `StepReachesExt` does not constrain intermediate PCs, so "the per-block facts keep the pc inside the image" does not follow from them. Rebase the line on the approved decision 3a(iii) approach: port the sentinel-LR and permission-preservation arguments, with explicit ELF and image hypotheses. State that confinement and the execution of an actual `ret` remain accepted residuals (see `reports/decisions/2026-12-22-checkpoint1.md`, and TRUSTED.md under T-4). Re-guess the hours.
   - **`row_sum`.** The 1–3-element path calls `multi_row_sum<float,4>` (`bl 0x33d4e10` at `0x33f730c`) with zero rows before the scalar loop. That callee is not in the pinned listings. Verifying it needs its bytes pinned, its zero-row behaviour and the call composition, or else an explicit trust decision. Re-guess the hours.
6. **Missing terms (§2 or §3).**
   - Add a line for review and fix rounds; Phase 1 needed five.
   - Add a line for proposing and getting owner approval of the new statements.
   - Give CI turnaround a separate allowance or a one-line rationale for leaving it out.
   - Optional, about 15 minutes: add `BodyPre` and `PromPre` non-vacuity witnesses (a concrete state satisfying each, proved by `decide` or `rfl` in an EVIDENCE file). Skip it if it does not fit quickly, and say so.
7. **Frame wording (§1 table, Spike A row).** "Everything else unchanged" should say: except the scratch registers V10, V11, V21 and V22; only `VL` is framed in the SVE state (not P0–P15, FFR or the high Z bits), which matters when composing with the SVE tail.
8. **LOG.md.** The session ran 05:34–06:14 by commit timestamps, but the logged items sum to about 0.95 h, and the build rate implied by the logged builds (about 93 per hour) differs from the 60–80 in the report. Correct the times against the commit timestamps, or mark them ±50%, and make the build rate consistent.
9. **Close.** Recompute the totals and the "37 h central, 25–58 h" line, and update the §6 decisions list if any item changed. Run lint and the local gates, then push `vm/work`, wait for green CI (including `approved-statements`), log costs and stop with a short summary of what changed in the numbers.
