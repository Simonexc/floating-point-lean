# Round-2 review (Fable, independent of the VM session): CP1 fixes `bec2c8e..e4bd0d0`

Run by the orchestrating session on 2026-12-21, read-only, on commit `e4bd0d0`.

**Verdict: READY FOR OWNER**, after a short clean-up list that changes no statement. No blocker.
Everything substantive that remains is an owner decision.

Checks run:
- `ci/model_hash.py` reproduces all three recorded hashes.
- `sha256sum -c ci/statements.sha256` passes (24 files).
- `compare_sum.py` exits 1 on truncated input, on an empty line and on a short case file.
- CI log of run 50787890097 (`c0607b0`, Neoverse-N2): audit 2,091 theorems / 0 violations; the 3
  fixtures fail as required; torch auto = SVE128 and default = DEFAULT, each 0 mismatches in 1,045,293.

## Resolution of round 1

- RESOLVED: B1, B4, S1, S3, N1, N3, and brief items 2–7.
- B2 is RESOLVED, apart from two disclosed limits:
  - model binding is a recorded hash plus a sample, not a full regeneration;
  - the statement gate is a tripwire that `--update` regenerates.
- B3 is RESOLVED by documentation, but the wording is wrong (F-1).
- S2 is RESOLVED. The flagship's realisability is documented, and n ≤ 2^46 is proved.
- S4 is PARTIAL (F-3).
- S5 is RESOLVED as evidence. P is not preserved through the prefix; the spike re-derives P0 instead.
  No real prefix → tail → suffix chain is instantiated.

## Should-fix

- **F-1. "First returned state" wording is wrong.** `TRUSTED.md:12` (ii) and
  `Trusted/Judgment.lean:32-34` say the outcome is checked at the first returned state.
  `StepReachesExt` (`Trusted/ISAExt.lean:165-172`) actually says that every path reaches *some* state
  satisfying `Returned ∧ CC ∧ post`. A returned state that fails the post is stepped past. When
  `x30₀ = entry` and the post already holds at entry, the call is discharged in zero steps.
- **F-2. Stale or overstated text.**
  - `phase1.md:19` says "every one listed here is proved", but `VisT1`/`VisContract`/`*V2_*` are
    unproved.
  - `phase1.md:166` cites "T-6(c)"; it is now T-6f.
  - `contract_v2.md:3-4` says v1 is "unchanged".
  - `contract_v2.md` §5 item 7 says the root imports are not added; they are.
  - `contract_v2.md` §4 and §6 cite uncommitted `.lake/work` logs.
- **F-3. CPU attribution.**
  - `reports/phase0.md:3-4,206` says N2, but run 50699988780 ran on V3.
  - The comment at `ci/arm/torch_sum_conformance.sh:5` is stale.
  - `Trusted/README.md:62,88` still says "pending runner".
- **F-4.** `ScheduleCertifiesV2` (`Proofs/ContractV2.lean:48`) lives outside the STATUS-headed,
  hashed statement set.
- **F-5.** `ci/audit_required.txt` omits:
  - `visContractV2_of_visT1V2`
  - `visContract_of_visContractV2`
  - `accSum_sumPost`
  - `accuracyV2_nonvacuous_554`
  - `infClause_nonvacuous`
  - `visPre_n_le_2pow46`
  - `stepExt_vlLen`

## Notes

- **N-1.** The lint covers only `lean/`, not `tests/**/*.lean` or `ci/*.lean`.
- **N-2.** The statement gate sees only files that have the STATUS header, and nothing enforces the
  header. The `Spikes/*/Atoms.lean` files are unhashed.
- **N-3.** `no_trap_insns.sh` greps disassembly text, so an undecodable `.inst` word passes. The
  `.raw.s` files are not hash-chained to the wheel.
- **N-4.** There is no hardware evidence for the T1V2 flags clause on the whole kernel. This is a
  Phase 2 obligation.
- **N-5.** There is no `VisContractV2` precondition witness, and `code` is unpinned. Both are
  disclosed.
- **N-6.** There are no v2-specific mutant kills (−0 on zeros, sNaN out, −∞ for `[+∞,0,0,0]`).
- **N-7.** The audit checks only `thmInfo` directly.
- **N-8.** Commit subjects `4e57c3c` and `c0607b0` name the reviewers. Tolerate the existing commits
  and avoid this from now on.
- **N-9.** Skeleton v2 keeps admissibility outside the judgment. Safety comes from `SumT1Trusted`, so
  this is acceptable.
- **N-10.** `check_model_binding.sh` took about 46 minutes of the Lean job.

## Owner decisions (recommendations)

1. **Contract v2, model level:** approve.
2. **Budget:** freeze `refDepthD`. Add any tighter budget later only as a strictly stronger v3.
3. **Binary `VisContractV2_*`/`VisT1V2_*`:** do not approve yet; treat the shape as the Phase 2 target.
   - Keep the general initial `*out = o`.
   - Accept "a zero" when `o = −0` for now.
   - Accept n ≥ 4, and schedule `row_sum` explicitly.
   - Keep `visMaxN = 2^61`.
   - Approve the ∞ clause as is.
4. **FPSR policy:** approve.
5. **Skeleton v2:** approve.
6. **Trusted rows:**
   - Approve T-3, T-4 (after F-1), T-5 (spikes), T-7 and T-8.
   - Keep T-6a–f, T-9 and T-10 as proposed.
   - Explicitly accept or reject the T-4 residual (no execution confinement, no "returned via `ret`").
7. **T1 route:** segment-and-glue, after two de-risking spikes.
8. **Phase 2 budget:** fund the spikes first.
9. **CI binding:** accept the sample, plus a weekly full regeneration.
10. **Statement gate:** on approval, compare against the approved text at a protected ref.
11. **Commit-message rule:** clarify it going forward.
