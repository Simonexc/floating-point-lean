# Log

Per session: plan, what was tried, what failed and why. Per proof: wall-clock hours, approximate tokens,
agent attempts (PLAN.md rule 7).

## 2026-12-22 — Phase 2 fixes after independent review (tasks/PHASE2_FIXES.md), VM session

**Plan:** the brief's items 1–6, from 17:09 UTC. Both reviews confirmed the flagship proof with caveats and no
blocker. No frozen file and no existing headline theorem changed. No subagents.

- **Merge.** `origin/main` (28bf372) merged into `vm/work`. `ci/check_approved.sh` now compares with
  `approved/cp2`: 19 files and 24 theorem types equal.
- **Byte checker.** The reviews' nested-comment literal was reproduced: the old script accepted it, while Lean
  evaluates its first byte as `0x9e`. The script no longer strips comments. It rejects any comment token after
  `def pinnedCode`, and requires the whole file to be the canonical rendering of the listing. Two new negative
  fixtures. `PinnedListing.lean` also compares the *evaluated* list with the listing (`#guard`).
- **Non-vacuity.** The `n = 4` proof generalised. `gState_hyps` proves every entry hypothesis for **every**
  input with `4 ≤ n ≤ 2^46 − 2^14` and every initial output word; `pinned_run_all` applies the headline there.
  Only the last `2^14` values below the proved bound `n ≤ 2^46` are undecided.
- **Labels.** `PinnedCode.lean` is headed EVIDENCE: it is data, not a proposed statement. README, TRUSTED and the
  estimate say that binary contract v2.2 is proved **and** that its statement is still PROPOSED.

- **Gates.** 88 recorded headline types: the 86 earlier ones unchanged, plus `gState_hyps` and `pinned_run_all`.
  Audit: 3,940 theorems, 0 violations. The merge also needed a new hash for `ci/approved_statements.txt` in
  `ci/statements.sha256`: main changed the file's comments at c3c072b without recording it.

**What failed (fixed):** three `by decide` goals about the general state had free variables; `rfl` or a closed form fixes them.

**Costs:** one session, no agents. Witness: 5 builds. Byte checker and guard: 1 attempt each. Tokens: not
recorded for this session.

## 2026-12-22 — Phase 2: the flagship T1 for the pinned binary (tasks/PHASE2_FLAGSHIP.md), VM session

**Plan:** the brief's items 1–6. Start 16:06 UTC. Budget stop at 28 h of agent time in total.

**Item 1, statement files: done. Candidate for `approved/cp2`: commit `928e96d55c6ae0ad8e7ded447262aeb5559e6e63`.**
The ref does not exist yet, so CI still compares with `approved/cp1` only (`APPROVED_REF` unchanged).
- The FPLean closure of `VisT1V2_SVE128`, computed in Lean, has 97 constants. 15 declarations were not
  approved before. They are now in three files that hold nothing else: `T1V2.lean`, `SpecVisBinary.lean`
  and `SpecFlags.lean`.
- **One of the 15 is not named in the decision record's list:** `SumTree.flags` (the OR of the FPSR flags of
  a tree, used by `accFlags`). It is approved by the closure rule. It was in the superseded v1 `Spec.lean`.
- Still PROPOSED, in other files: `VisT1V2_DEFAULT` (`T1V2Default.lean`), `visStackDEFAULT`, `fpsrExcMask`,
  `FpsrPost` and the `VisContract*` family.
- No type changed: `ci/required_types.sha256` is byte-identical, and the type and value of every constant in
  the closure have the same expression hash and the same `pp.all` text before and after the move.
- The manifest has 19 files, 200 declarations and 24 theorem types (was 16, 185 and 22). The two new theorem
  types are `visPre_input_below_2pow48` and `visPre_n_le_2pow46`, now stated only in approved vocabulary.

**Items 2–5: done. `VisT1V2_SVE128 pinnedCode` is proved with no hypotheses** (`visT1V2_SVE128_pinned`,
commit `253f812`), and so is binary contract v2.2 (`visContractV2_2_SVE128_pinned`). Not yet reviewed
independently, so Phase 2 is not claimed complete.
- **Kit** (`Proofs/SVE128/Kit.lean`, `KitMem.lean`, `KitLoop.lean`): stores change the base state of `Tr`,
  so every other rule applies unchanged after a store.
- **18 fields** in five parallel streams: all proved as stated, none restated, none false. Every statement was
  compared with the `.raw.s`, operand order included.
- **Pinned bytes:** `pinnedCode` is a literal of 1,476 bytes. `CodeWords pinnedCode` is by `decide +kernel`.
  `tools/checks/pinned_code.py` ties it to the wheel manifest in CI, with three negative fixtures.
- **Entry witness:** `wState_hyps` proves every entry hypothesis at a concrete state with `n = 4`, and
  `pinned_run` applies the theorem there. `Proofs/RealisableV2.lean` was not needed: it bounds `n` from above.
- **Gates:** five headline theorems added (86 recorded types; the 81 earlier ones unchanged). Audit:
  3,903 theorems, 0 violations.

**What failed and why (all fixed):**
- `lake env lean <file>`, as the brief asks, cannot find `ProofLib` on this VM. `lake lean <file>` was used.
- The generic loop proof ran for minutes, because its register lookups nested. Flat values per step: 5 s.
- The `fstep` macro in the kit had a wrong argument name. Stream D found it and worked around it; fixed.
- The audit rejected the first version of the headline: `pinnedCode` and the witness state were in files not
  pinned by `ci/statements.sha256`. Both files now carry a STATUS header and are recorded.

**Costs** (UTC). The stream rows are **harness-reported** (start, end, duration, tokens) and cannot be audited
from the repository. The lead's rows are from its own timestamps and the commits.

| Who | Fields or items | Start | End | Agent time | Tokens (approx.) | Attempts |
|---|---|---|---|---|---|---|
| Lead | items 1, 2; `vtIdx` | 16:06:42 | 16:32:24 | 0.43 h | not recorded | kit loop rule 2; others not recorded |
| Stream A | `pro1`, `pro2`, `sideLp` | 16:32:28 | 16:36:06 | 0.06 h | 263 k | 1 agent run |
| Stream B | `pro3`, `sideSmallN`, `sideNoBlk` | 16:32:30 | 16:33:48 | 0.03 h | 268 k | 1 agent run |
| Stream C | `left1`–`left3`, `leftLoop`, `sideNoLeft`, `sideNoVt` | 16:32:28 | 16:34:26 | 0.04 h | 258 k | 1 agent run |
| Stream D | `comb2`, `vtLoop`, `fold` | 16:32:30 | 16:36:27 | 0.07 h | 299 k | 1 agent run |
| Stream E | `sveTail`, `store` | 16:32:29 | 16:34:56 | 0.04 h | 277 k | 1 agent run |
| Lead | items 4, 5 (in parallel with the streams) | 16:32:24 | 16:40:47 | 0.14 h | not recorded | pinned bytes 2; headline audit 2 |

Tokens and attempts **per field** were not recorded: each stream wrote its fields together in one run, and the
number of builds inside a run was not logged. The five streams used about 1.37 M tokens.

Total to the final theorem: about 0.8 h of agent time, 0.57 h of wall-clock time.

## 2026-12-22 — Integration-skeleton fixes after review (tasks/PHASE2_INTEGRATION_FIX.md), VM session

**Plan:** the brief's items 1–7 in its 2 h box (from 11:47 UTC). Both reviews said NOT READY: as
committed, `sveTail` and `sideNoTail` promised `*out = o` with nothing in their entry giving it, and
`pro1` and `store` were false when the pointer array or the output word aliases the frame. Also:
`VisT1V2_SVE128` is PROPOSED, not approved. Phase 2 proper is still not funded. No agents. No
approved file touched; S5 not triggered.

**Outcome:**
- **Output word.** `OutIs` is out of `CutStore`. The entry fact is carried by the composition
  (`MemO`, `seqO`), and `store` takes it in its entry predicate.
- **Aliasing.** `Region` has `Disj code E` as a hypothesis. The proved fields needed only an extra
  unused argument.
- **Audit.** All open fields are audited, one line each, in the `Regions.lean` module doc. No
  further false field was found.
- **Spot checks.** `sideNoTail`, `epi` and `comb1` are proved and plugged in. 8 of 26 fields
  (100 of 369 instructions) are now proved, and 18 are open.
- **Operand order.** `combine`, `vecTail` and `hsum` (also `foldAcc` and the SVE tail) match the
  code, so there is no S5 stop.
- **Report.** §8.5 is new. Open fields are 6–15 h. Flagship T1 remaining is 18 h (11–28 h); with
  the separate lines 38 h (25–56 h).

**What failed and why (all fixed):**
- `j1` (the `movi .2s` form) is in a module the integration files do not import, so it was redefined
  as `iMoviD2`.
- Decode-fact names clashed with `Outer.lean`'s `de0…`; they were renamed.
- `rw` with the read-permission facts hit a dependent `Decidable` instance in `execLdp`; `simp only`
  was used instead.
- A `set` with a placeholder state could not be elaborated. The last two epilogue steps became a
  lemma (`epi_last`), stated over any `Tr` state.

**Costs:**
- Wall: about 0.2 h to the commit (11:47 → 11:58), then the CI wait.
- 1 attempt.
- About 15 `lake build` runs.
- Peak RSS: about 4.75 GB (audit).
- Lean: +395 lines (3,449 in 13 files; `Small.lean` 323).
- About 0.4 M tokens.

## 2026-12-22 — Integration-skeleton spike (tasks/PHASE2_INTEGRATION_SPIKE.md), VM session

**Plan:** the brief's items 0–5 in its 4 h box (09:58 → 13:58 UTC): the region table, the skeleton
`RegionFacts code → VisT1V2_SVE128 code` (statement PROPOSED, not approved) with every non-code fact proved or named, the shape check
of the body and promotion fields against the spikes' lemmas, then the stretch (the stack-writing
`Tr` and the outer block iteration). No agents. No approved file touched; S5 not triggered.

**Outcome:** all of items 1–3 closed by 10:53.
- `skeleton` is proved with no `ModelFacts`: the value and flag model equalities are proved
  (`rmain_eq`, `gmain_eq`).
- The `body` and `prom` fields are discharged from `bodyLoop` and `promoteStep` without changing a
  field.
- The block entry with its `stp q` spills, the reload and the block counter are proved and composed
  (`outer_iter`).
- `skeleton_open` leaves 21 region facts (280 instructions) and the code words as the only
  hypotheses.
- The re-estimate is in `reports/phase2_estimate.md` §8: flagship T1 remaining 16 h (10–27 h); with
  `row_sum` and first return, 36 h (24–55 h).

**What failed and why (all fixed):**
- `MemOK`'s field `code` shadowed the parameter, so it was renamed `codeAt`.
- `shift64` takes the shift mod 64, so `tr_addR` needs `sh < 64`.
- `first | exact …` over `interval_cases` branches hit `whnf` timeouts; it was replaced by explicit
  per-case `simpa`.
- Dependent `rw` on `(leBytes128 v).length` needed a generalised length hypothesis.
- One implicit memory argument unified wrongly and needed named arguments.

**Costs:**
- Wall: 0.95 h to the commit (09:58–10:54:44): proofs to 10:53, then the report and gates in
  the last two minutes; then 0.54 h waiting for CI (push about 10:55, green 11:27). (Corrected after
  review: the first version logged "0.3 h after 10:53" for report, gates and push, which the
  commit time 10:54:44 rules out.)
- 1 attempt.
- About 83 `lake build` runs, failures included.
- Peak RSS 4.75 GB.
- 3,054 Lean lines.
- About 1.2 M tokens.

## 2026-12-22 — Corrections to the re-estimate after review (tasks/PHASE2_SPIKES_FIX.md), VM session

**Plan:** the brief's items 1–9: text corrections to `reports/phase2_estimate.md` and to this log, from
the two independent reviews of the spikes (`reports/reviews/2026-12-22-astra-spikes.md`,
`reports/reviews/2026-12-22-fable-spikes.md`). No Lean changes, no approved files, no new spike.

**Outcome:** the estimate is corrected; §7 of the report lists every change. The numbers moved:
- flagship T1 proof work: 26 h (18–40 h) became 30 h (19–43 h);
- with the new lines for review rounds, statement approval and CI: 39 h (24–56 h);
- with `row_sum` and first return: 37 h (25–58 h) became 59 h (38–84 h).

The upper ends are marked unverified until the integration-skeleton spike.

**Not done:** the optional `BodyPre`/`PromPre` non-vacuity witnesses. A concrete state with code,
permissions and readable data in the vendor `Mem` did not look like a 15-minute `decide` job, so they
were skipped (the report says so).

**Not in the brief, left open:** two of the Fable review's notes. The spike theorems are not listed in
`ci/audit_required.txt` (note 8), and `Body/Loop.lean`, `Body/Glue.lean` and `Cascade/Model.lean` mix
statement-shaped definitions with proofs (note 9).

**Costs:** wall about 0.1 h (07:13–07:20, to the commit); 1 attempt; about 80 k tokens; no builds besides the gates.

## 2026-12-22 — Phase 2 de-risking spikes and re-estimate (tasks/PHASE2_SPIKES.md), VM session

**Plan:** the brief's items 0–4. Item 0 is a text fix to `OPERATING_PLAN.md` (§7: the `approved/**` ruleset
has no bypass actor). Spike A is the unrolled 8-accumulator body; Spike B is one cascade promotion step,
on both the model and the code level. Then `reports/phase2_estimate.md`. No agents. No approved file
was touched.

**Outcome:** both spikes were proved well inside their 8 h boxes. The new estimate for the flagship
binary T1 is 26 h central, 18–40 h range (was 40–65 h, upper bound unknown); `row_sum` and the
first-return corollary are separate lines. Details and measurements are in `reports/phase2_estimate.md`.

**Costs:**

| Item | Wall | Attempts | Tokens (approx.) | Lean lines | Builds (first green / total) | Peak RSS |
|---|---|---|---|---|---|---|
| 0 Housekeeping | < 0.1 h (to 05:34) | 1 | 20 k | — | — | — |
| A `Spikes/Body` | 0.32 h (05:35–05:54) | 1 | 500 k | 1,079 | 21 / 33 | 4.23 GB |
| B `Spikes/Cascade` | 0.27 h (05:55–06:11) | 1 | 350 k | 1,055 | 19 / 23 | 2.42 GB |
| 3 Re-estimate | 0.05 h (06:11–06:14) | 1 | 100 k | — | — | — |

*Corrected after review:* times are checked against the commit timestamps (session about 05:30–06:14;
the items sum to about 0.7 h, not the 0.95 h first logged). The 56 builds of A and B in 0.6 h are
about 90 builds per hour; `reports/phase2_estimate.md` now uses that rate.

**What was tried and what failed:**
- Spike A: a literal ProofLib segment is impossible, because ProofLib cannot execute `FADD .4S`. The body
  was proved as one full-state `StepExt` block (as the SVE-tail spike), with ProofLib glue on both sides.
  - Two timeouts: 128-bit bit-level `ext` on `read128`, and the FPSR OR reordering done inline (170 s).
  - Fixes: the row chunk was stated in the `lanes22` shape and read through `read64`; the reordering
    moved into its own lemma (`body_flags`).
- Spike B: the first code-level attempt unrolled all 53 steps in one theorem, with nested
  register-file terms. It ran out of heartbeats after 136 s. It was replaced by two generic lemmas
  (`foldRun` for any level's FADD fold, `movRun` for zeroing moves), in continuation style over
  `StepReachesExt`. With those, the whole proof compiles in under 5 s per module.
  - Smaller fixes: `List.getD` lemma names; deprecated `if_pos`/`if_neg` replaced; an explicit `Nodup`
    hypothesis added to `foldRun`.

## 2026-12-22 — Apply the Checkpoint 1 decisions, part 2 (tasks/CP1_APPLY_DECISIONS_2.md), VM session

**Plan:** the brief's items 1–4: the orchestrator's six resolutions, then split the mixed statement
files so that every compared file is wholly approved, then a check against future mixing. No proof
work; spikes not started. No agents.

**Outcome:** done; details in `reports/phase1.md` §15. 185 approved declarations in 16 compared files,
and 22 compared theorem types.

**What was tried and what failed:**
- The split was done by cutting the source text, with moved blocks and docstrings verbatim. Before the
  move, the `pp.all` printed type and value of each of the 32 moved declarations were recorded in a
  temporary module that was deleted afterwards. They were recorded again after the move: all 32 equal
  (table below).
- First full build after the split: everything compiled; only the audit's pin check failed, because the
  new files were not yet hashed. Fixed by `check_statements.sh --update`.
- `ApprovedDeclsCheck.lean` first failed to elaborate: `List.get!` does not exist in this Lean
  version, and `Nat` annotations were needed on two counters.
- Adding the `ApprovedDeclsCheck` lean_lib changed `lakefile.toml`, which every model hash covers. With
  the old `lakefile.toml` the recorded hashes come back exactly, so only the hash lines were updated.

**Moved declarations, before/after** (sha256 of the `pp.all` printed type and value, first 16 hex
digits; "before" taken at `32072b2`):

| Declaration | Now in | type sha256 before | after | value sha256 before | after | |
|---|---|---|---|---|---|---|
| `FPLean.Skeleton.SkeletonSumTrusted` | `Skeleton.SpecTrustedV1` | `57d968860fabe100` | `57d968860fabe100` | `f68c134761aca366` | `f68c134761aca366` | equal |
| `FPLean.Skeleton.SumAdmissible` | `Skeleton.SpecRealV1` | `fb108fc414466f86` | `fb108fc414466f86` | `00b03b2648d2bf59` | `00b03b2648d2bf59` | equal |
| `FPLean.TorchSum.V2.FpsrPost` | `Kernels.TorchSum.SpecV2Binary` | `85dd6c3b3a433dea` | `85dd6c3b3a433dea` | `f4d1b55858a36e8b` | `f4d1b55858a36e8b` | equal |
| `FPLean.TorchSum.V2.SpecialPost` | `Kernels.TorchSum.SpecV2Superseded` | `fcaccd5ef72717d0` | `fcaccd5ef72717d0` | `75ab1e50a9aa5fa4` | `75ab1e50a9aa5fa4` | equal |
| `FPLean.TorchSum.V2.SumPost` | `Kernels.TorchSum.SpecV2Superseded` | `fcaccd5ef72717d0` | `fcaccd5ef72717d0` | `bb0630c8fec00de4` | `bb0630c8fec00de4` | equal |
| `FPLean.TorchSum.V2.TorchSumContractV2` | `Kernels.TorchSum.SpecV2Superseded` | `fb79996d2f0bb8d7` | `fb79996d2f0bb8d7` | `1477bea95a49e60f` | `1477bea95a49e60f` | equal |
| `FPLean.TorchSum.V2.VL128` | `Kernels.TorchSum.SpecV2Binary` | `289acfbcd489be44` | `289acfbcd489be44` | `29cc870c6467a002` | `29cc870c6467a002` | equal |
| `FPLean.TorchSum.V2.VisCodeAt` | `Kernels.TorchSum.SpecV2Binary` | `357fa97656018e6c` | `357fa97656018e6c` | `82a758f77e15959e` | `82a758f77e15959e` | equal |
| `FPLean.TorchSum.V2.VisContractV2_DEFAULT` | `Kernels.TorchSum.SpecV2Binary` | `eab6d534a97921cd` | `eab6d534a97921cd` | `60a5feb60f54ea99` | `60a5feb60f54ea99` | equal |
| `FPLean.TorchSum.V2.VisContractV2_SVE128` | `Kernels.TorchSum.SpecV2Binary` | `eab6d534a97921cd` | `eab6d534a97921cd` | `f4e3e43d07cf6efd` | `f4e3e43d07cf6efd` | equal |
| `FPLean.TorchSum.V2.VisContractWith` | `Kernels.TorchSum.SpecV2Binary` | `dcb02e74dc81be55` | `dcb02e74dc81be55` | `9adba763fac3ca16` | `9adba763fac3ca16` | equal |
| `FPLean.TorchSum.V2.floatBytes` | `Kernels.TorchSum.SpecV2Binary` | `96b9069eefe08096` | `96b9069eefe08096` | `e174120ffa0ea219` | `e174120ffa0ea219` | equal |
| `FPLean.TorchSum.V2.fpsrExcMask` | `Kernels.TorchSum.SpecV2Binary` | `2160791698e6ab68` | `2160791698e6ab68` | `cbf7f80825bd3265` | `cbf7f80825bd3265` | equal |
| `FPLean.TorchSum.V2.visContractPost` | `Kernels.TorchSum.SpecV2Binary` | `434bc33ba9b89c7e` | `434bc33ba9b89c7e` | `68acce192740591f` | `68acce192740591f` | equal |
| `FPLean.TorchSum.V2.visMaxN` | `Kernels.TorchSum.SpecV2Binary` | `3d1917aa425fd705` | `3d1917aa425fd705` | `1a8823f3a2540867` | `1a8823f3a2540867` | equal |
| `FPLean.TorchSum.V2.visPost` | `Kernels.TorchSum.SpecV2Binary` | `40c9b3b2a90b9206` | `40c9b3b2a90b9206` | `e3480cf6ac37d261` | `e3480cf6ac37d261` | equal |
| `FPLean.TorchSum.V2.visPre` | `Kernels.TorchSum.SpecV2Binary` | `d0713349270adde2` | `d0713349270adde2` | `97e664bbec99f5d6` | `97e664bbec99f5d6` | equal |
| `FPLean.TorchSum.V2.visSpec` | `Kernels.TorchSum.SpecV2Binary` | `13ea02a579c48497` | `13ea02a579c48497` | `838a25bce1c861e9` | `838a25bce1c861e9` | equal |
| `FPLean.TorchSum.V2.visStackDEFAULT` | `Kernels.TorchSum.SpecV2Binary` | `3d1917aa425fd705` | `3d1917aa425fd705` | `829dc8d827239472` | `829dc8d827239472` | equal |
| `FPLean.TorchSum.V2.visStackSVE128` | `Kernels.TorchSum.SpecV2Binary` | `3d1917aa425fd705` | `3d1917aa425fd705` | `6569273c0e9f5748` | `6569273c0e9f5748` | equal |
| `FPLean.TorchSum.V2_1.FpsrPost` | `Kernels.TorchSum.SpecV2_1Binary` | `85dd6c3b3a433dea` | `85dd6c3b3a433dea` | `ede2b51ca99378ab` | `ede2b51ca99378ab` | equal |
| `FPLean.TorchSum.V2_1.TorchSumContractV2_1` | `Kernels.TorchSum.SpecV2Superseded` | `fb79996d2f0bb8d7` | `fb79996d2f0bb8d7` | `ec845197179e41af` | `ec845197179e41af` | equal |
| `FPLean.TorchSum.V2_1.VisContractV2_1_DEFAULT` | `Kernels.TorchSum.SpecV2_1Binary` | `eab6d534a97921cd` | `eab6d534a97921cd` | `b2b6b5aa8996bb89` | `b2b6b5aa8996bb89` | equal |
| `FPLean.TorchSum.V2_1.VisContractV2_1_SVE128` | `Kernels.TorchSum.SpecV2_1Binary` | `eab6d534a97921cd` | `eab6d534a97921cd` | `bf0b85ad010a5b1e` | `bf0b85ad010a5b1e` | equal |
| `FPLean.TorchSum.V2_1.VisContractWith` | `Kernels.TorchSum.SpecV2_1Binary` | `dcb02e74dc81be55` | `dcb02e74dc81be55` | `89dd01ffc44ed258` | `89dd01ffc44ed258` | equal |
| `FPLean.TorchSum.V2_1.fpsrExcMask` | `Kernels.TorchSum.SpecV2_1Binary` | `2160791698e6ab68` | `2160791698e6ab68` | `cb5764c7a8b38cd8` | `cb5764c7a8b38cd8` | equal |
| `FPLean.TorchSum.V2_1.visContractPost` | `Kernels.TorchSum.SpecV2_1Binary` | `434bc33ba9b89c7e` | `434bc33ba9b89c7e` | `9014f4a6a8e5d54d` | `9014f4a6a8e5d54d` | equal |
| `FPLean.TorchSum.V2_2.VisContractV2_2_DEFAULT` | `Kernels.TorchSum.SpecV2_2Binary` | `eab6d534a97921cd` | `eab6d534a97921cd` | `e03e444ee7564677` | `e03e444ee7564677` | equal |
| `FPLean.TorchSum.V2_2.VisContractV2_2_SVE128` | `Kernels.TorchSum.SpecV2_2Binary` | `eab6d534a97921cd` | `eab6d534a97921cd` | `c177872151469f47` | `c177872151469f47` | equal |
| `FPLean.TorchSum.V2_2.VisContractWith` | `Kernels.TorchSum.SpecV2_2Binary` | `dcb02e74dc81be55` | `dcb02e74dc81be55` | `dd0709e770cca2c3` | `dd0709e770cca2c3` | equal |
| `FPLean.TorchSum.V2_2.astraX` | `Kernels.TorchSum.SpecV2_2Examples` | `d7a435c348edf461` | `d7a435c348edf461` | `88d433a48624e6d5` | `88d433a48624e6d5` | equal |
| `FPLean.TorchSum.V2_2.visContractPost` | `Kernels.TorchSum.SpecV2_2Binary` | `434bc33ba9b89c7e` | `434bc33ba9b89c7e` | `01541fd69bd3d883` | `01541fd69bd3d883` | equal |

**Costs (wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens |
|---|---|---|---|
| Orchestrator: snapshots, split, manifest, check and fixtures, docs, builds, CI wait | ~1.6 h (03:20–05:00 UTC) | 2 full builds and audits, 1 local fast binding run, 6 temporary Lean modules | ~0.3 M |

Other costs:
- CI: one full regeneration (about 7 runner-hours).

## 2026-12-22 — Apply the Checkpoint 1 owner decisions (tasks/CP1_APPLY_DECISIONS.md), VM session

**Plan:** the brief's items 1–7. Statuses and CI only; no statement meaning changed, no proof touched,
spikes not started. No agents.

**Outcome:** done; details in `reports/phase1.md` §14. Approved list in `ci/approved_statements.txt`
(181 declarations, 16 compared files, 22 theorem types). One status left open for the owner:
`Spikes/Sum/SpecModel.lean`, which `SumT1Trusted` depends on.

**What was tried and what failed:**
- The approved set was computed in Lean, in a temporary module built with `lake build` and then deleted.
  `lake env lean` on a scratch file could not load `ProofLib`, because two vendor packages both provide
  that module name. The set is the decision roots plus the transitive closure of their FPLean
  dependencies.
- The comparator fixtures first failed because the manifest was not yet committed (they read `HEAD`).
  They passed once it was committed, and also in a depth-1 clone (CI's lean job checkout is shallow).
- The line-1 header changes moved the three recorded model hashes, because `ci/model_hash.py` hashes raw
  bytes. Restoring line 1 in a scratch worktree gave exactly the recorded hashes, so only the hash lines
  were updated; the full regeneration of run 50951908693 re-checked every digest.
- The `approved-statements` job log could not be downloaded without a token (`gh` is not installed and
  the logs API returned 403). The script now also emits its failure reason as an `::error` annotation,
  which the public check-runs API returns.

**CI runs:**

| Run | Commit | Result |
|---|---|---|
| 50951908693 | `8e05540` | lean, model-deps, arm-cosim, all 12 full-regeneration shards and model-full-mark green; artifact `model-full-ok-8e05540…` uploaded (not expired); `approved-statements` failed in its comparator step (exit 1), log not readable without a token |

**Costs (wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens |
|---|---|---|---|
| Orchestrator: classification (Lean closure), manifest, headers, comparator, markers, fixtures, docs, local build/audit/fixtures/fast binding, CI wait | ~2.0 h (01:15–03:15 UTC) | 1 full build and audit, 1 local fast binding run, 4 Lean enumeration builds, 1 shallow-clone fixture run | ~0.4 M |

Other costs:
- CI: one full regeneration for `8e05540` (12 shards, 28–46 min each, about 7 runner-hours).

## 2026-12-22 — Checkpoint 1 corrections, round 5 (tasks/CP1_FIXES_R5.md), VM session

**Plan:** the brief's five items. Gates and text only; no proof work, no statement changed, no plant
commit. I did these myself; no agents.

**Outcome:** all items done; details in `reports/phase1.md` §13. Stopped; Phase 2 not started; no
self-review.

**What was tried and what failed:**
- B16: `sort` removed; the dependency list is recorded and read back with builtins and count-checked
  twice. The new fixtures were run against the round-4 scripts: the four B16 cases and the
  duplicate-plus-drop case all fail there, as required (the round-4 binding script accepted the
  duplicate list and ran all its chunks, which took about 4 minutes locally).
- Two new fixtures first failed for a fixture bug (`env PATH=… gx …` instead of `gx env PATH=…`); the
  helper now prints the decision and its reason when a control fails.
- The first commit split put all `run.sh` changes into one commit with mismatched messages; regrouped
  before pushing.
- The branch-protection and ruleset facts come from the public GitHub API (`gh` is not installed).

**Costs (wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens |
|---|---|---|---|
| Orchestrator: gates, fixtures, text, local build/audit/fast binding, CI wait | ~1.3 h (23:59–01:15 UTC) | 1 full build and audit, 1 local fast binding run, 1 sensitivity run against round-4 scripts | ~0.25 M |

Other costs:
- CI: one full regeneration for `9d07fb3` (12 shards, 23–55 min each, about 8 runner-hours).

## 2026-12-21 — Checkpoint 1 corrections, round 4 (tasks/CP1_FIXES_R4.md), VM session

**Plan:** the brief's seven items, in order. Gate defects and text only. I did these myself.
- One agent proved the review's v2.2 counterexample as a theorem, so that the corrected scope
  statement is checked rather than only stated.
- One fetch agent quoted the Rattle ray-tracer termination condition.

**Outcome:** all items done; details in `reports/phase1.md` §12, decisions in §7. Stopped; Phase 2
not started; no self-review.

**What was tried and what failed:**
- The round-3 wheel negative controls were vacuous: the label was run as the command. The round-4
  self-test shows why the fix needs the diagnostic as well as the exit status. The regressed checker
  still exited nonzero (it crashed on the missing file), and only the diagnostic check caught it.
- A first draft of my §12 note on `Expr.proj` said `getUsedConstants` follows projections. I then
  wrongly concluded it does not and recorded a known limit. Round 5 retracted that: Lean v4.36.0's
  `Lean/Util/FoldConsts.lean` visits the structure name of `.proj`, so there is no limitation.
- The mask theorems were first appended after the namespace's `end`; moved inside before the first
  build.
- The revert-run poller was started with a wrong run id; it was stopped and restarted.

**Costs (wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens |
|---|---|---|---|
| v2.2 scope counterexample (agent) | 0.05 h | 1 build, 1 axiom check | ~0.06 M |
| Rattle quote (fetch agent) | 0.01 h | 1 fetch | ~0.02 M |
| Orchestrator: gates, fixtures, text, decisions, self-test, CI waits | ~2.6 h (20:10–22:50 UTC) | 1 full build and audit, 1 local fast binding run | ~0.45 M |

Other costs:
- CI: two full regenerations, about 7 runner-hours for `9ceb6d5`. The plant's 12 shards stopped at
  the hash check, about 8 minutes each.

**Hardware runs** (CPU from `lscpu`):

| Run | CPU | Result |
|---|---|---|
| 50896348953 (`9ceb6d5`) | N2 | all green, full regeneration green |
| 50906904484 (plant `a5a0712`) | N2 | every planted gate fails as required |
| 50911538598 (revert `bea3c70`) | N2 | all green; full regeneration skipped |

## 2026-12-21 — Checkpoint 1 corrections, round 3 (tasks/CP1_FIXES_R3.md), VM session

**Plan:** the brief's items in order. I did the first-return wording, the gates, the pinning,
the evidence text and the decision list myself. One agent drafted and proved contract v2.2
(item 4), and one fetch agent checked the Rattle passages (item 5).

**Outcome:** all items done; details in `reports/phase1.md` §11, decisions in §7. v2.2 is proved
at the model level with no open obligation. Stopped; Phase 2 not started; no self-review.

**What was tried and what failed:**
- The new pin check in the audit found 23 unhashed definitions in headline statements, more than
  the review listed: the spike glue `faddV4S*`, `SumTreeWitness`, `ConcreteRun` and `Reentry`.
  - Witness inputs and `NoUFC` were moved into `StatementInputs.lean`.
  - Spike glue files are hashed through `ci/pinned_files.txt`.
  - The 56 existing type hashes are unchanged, so the moves did not change meaning.
- The first round-3 push (`21466b7`) failed only in the Lean job: `apt-get install` of the AArch64
  binutils ran without `apt-get update`, so the trap fixtures had no disassembler and failed closed.
  - Fixed in `be8fcfd`.
  - The local, unpushed docs, plant and revert commits were rebuilt on top of the fix, so that the
    plant would run on a tree with working gates. No pushed commit was rewritten.
- During the rebuild a mistyped `git revert -q` failed, and the `--amend` after it renamed the local
  plant commit. This was caught at once and redone; nothing was pushed in between.
- The Build step failed on the plant too, because `lake build`'s default targets include the audit.
  This is expected; it is recorded in the self-test file.

**Costs (wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens |
|---|---|---|---|
| Contract v2.2 (agent) | 0.2 h | 4 builds, 3 axiom checks | ~0.16 M |
| Rattle passages (fetch agent) | 0.01 h | 4 fetches | ~0.04 M |
| Orchestrator: gates, pinning, fixtures, text, decisions, self-test, CI waits | ~4.1 h (15:45–19:50 UTC) | 3 full builds and audits, 2 local binding runs | ~0.7 M |

Other costs:
- CI: three full regenerations (`21466b7`, `2f7eb54` and the plant), about 7 runner-hours each.
- Local binding: the fast sample takes 3 min and full shard 9 about 4 min on 64 cores.

**Hardware runs** (CPU from `lscpu`):

| Run | CPU | Result |
|---|---|---|
| 50841273453 (`21466b7`) | N2 | ARM and full regeneration green; Lean job red (disassembler install) |
| 50854311414 (`2f7eb54`) | V3 | all green, full regeneration green |
| 50864202601 (plant `ac7a8df`) | N2 | every planted gate fails as required |
| 50874609715 (revert `60dcf4b`) | N2 | all green; full regeneration skipped (dependencies verified) |

## 2026-12-21 — Checkpoint 1 corrections, round 2 (tasks/CP1_FIXES_R2.md), VM session

**Plan:** the brief's seven items, in order. I did the gates, the trusted-base and report text and the
decisions list myself. Three agents ran in parallel: the SVE prefix spike (item 2), the contract v2.1
draft with mutant kills and the S10 theorem (item 4), and the Rattle reading (item 5).

**Outcome:** all items done; details in `reports/phase1.md` §10, decisions in §7. Stopped; Phase 2 not
started. No Fable review was run this round (the orchestrator runs both reviews).

**What was tried and what failed:**
- While planting, the lint was found to miss `set_option … in axiom …`. The axiom pattern now matches
  anywhere on a code line, and the audit's message was reworded so the pattern does not hit it.
- With a single file argument, `grep -rn` omits the file name, so the comment filter broke. Fixed
  with `-H`.
- `Lean.trustCompiler` and `Lean.ofReduceBool` do not exist under those names in Lean 4.36, so the
  audit plant used a declared axiom instead.
- The Lean job logs need authentication (no `gh` on the VM), so the planted Lean failures were
  attributed by rerunning the gates locally on the planted tree.
- In the planted run every full-regeneration shard failed, not only shard 0: each shard checks the
  committed torch output, so P11 reaches all of them. This is correct behaviour.

**Costs (wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens |
|---|---|---|---|
| SVE prefix P preservation and chain (agent) | 0.4 h | 16 Lean runs (11 builds) | ~0.2 M |
| Contract v2.1, mutant kills, S10 (agent) | 0.3 h | 15 Lean runs | ~0.25 M |
| Rattle reading (agent) | 0.03 h | 13 fetches | ~0.1 M |
| Orchestrator: gates, fixtures, audit, text, decisions, self-test | ~2 h | 4 full builds and audits | ~0.4 M |

Other costs:
- Local model binding: 3.3 min for the sample (64 cores, was 18 min single-threaded); 35 min for the
  full regeneration (about 24 CPU-hours).
- CI full regeneration: 12 shards of 27–54 min, about 7 runner-hours per run.

**Hardware runs** (CPU from `lscpu`):

| Run | CPU | Result |
|---|---|---|
| 50809640207 (`1f9676e`) | N2 | all gates pass, full regeneration green |
| 50809777974 (plant `5117548`) | V3 | every gate fails as required |
| 50809788925 (revert `21e161a`) | V3 | all gates pass |
| 50810176790 (`c1d69af`) | N2 | all gates pass |

## 2026-12-21 — Checkpoint 1 corrections pass (tasks/CP1_FIXES.md), VM session

**Plan:** the brief's seven items, in order. I did items 1–4 myself. Items 5 (contract v2; skeleton
v2) and 6 (SVE spike) went to three parallel agents, each limited to two heavy Lean processes.

**Outcome:** all items done; details in `reports/phase1.md` §9. Stopped; Phase 2 not started.

**What was tried and what failed:**
- Every Astra claim I checked was true; none was disputed.
- Audit-library typing:
  - `run_cmd` with a multi-line argument does not parse;
  - `MessageData` counters needed explicit `Nat`.

  Each took one retry.
- The first lint regex for `axiom` declarations hit a doc-comment line; it was tightened to
  `axiom name … :`.
- `ci/statements.sha256` briefly listed an uncommitted agent file. One CI run (`e039548`) is
  therefore expected to fail its statement step; fixed in `e065f6c`.
- `torchsum_model --depth` at n = 2^31 does not finish in 100 s, so D(2^31) = 461 came from `#eval`.
- Gate self-test: the planted commit `fcade9e` deliberately fails lint and the audit, and was
  reverted at once (`fc2cbe8`). This is the one intended exception to "lint and audit before every
  push".

**Costs (agent wall-clock, attempts, approximate tokens):**

| Work | Wall-clock | Attempts | Tokens | Lean lines |
|---|---|---|---|---|
| Contract v2 (agent) | 0.4 h | ~30 Lean runs | ~0.3 M | 1,247 |
| Skeleton v2 (agent) | 0.05 h | 4 builds | ~0.1 M | 314 |
| SVE spike (agent; 6 h time-box) | 1.0 h | ~65 Lean runs | ~0.3 M | 1,407 |
| Orchestrator: evidence, gates, audit, TRUSTED, reports | ~2.5 h | – | ~0.4 M | – |

Other costs:
- Model-digest regeneration: 59 s for FP (20 jobs); 26 min for the 14 × 10^7 programs (40 jobs); the
  conformance model about 3 min.
- `ci/check_model_binding.sh`: 18 min single-threaded.

**Hardware runs** (CPU from `lscpu`):

| Run | CPU | Result |
|---|---|---|
| 50772885339 | V3 | all gates pass |
| 50773983031 | N2 | all gates pass |
| 50779743107 (planted) | N2 | every gate fails as required |
| 50787890097 (final HEAD `c0607b0`) | N2 | **all gates pass**: Lean job (build, audit, fixtures, lint, statements, model binding) and ARM job (fp_cosim, prog_cosim, no_trap_insns, torch_sum_conformance) |

**Fable review of this pass** (`reports/reviews/2026-12-21-fable-cp1-fixes.md`): accept with
corrections, no blocker. All five majors and the minors were acted on in `c0607b0` (response table at
the end of `reports/phase1.md` §9). The follow-up cost about 1 h of orchestrator wall-clock (~0.2 M
tokens). That includes a 30-min local binding run on the planted tree and one local semantic plant
(caught).

## Phase 1 summary (2026-12-21): stopped at Checkpoint 1, awaiting the owner

Report: `reports/phase1.md`, with decisions requested in §7.

Proved (all statements PROPOSED):
- **Bridge:** scalar `FADD`, vector `FADD .4S` (per lane) and `FADDA` (left fold) against real RNE
  rounding.
- **Trusted ISA extension (T-3)** for the two forms AlphaProof rejects, proved conservative over
  AlphaProof.
- **Generic T2:** tree depth and γ form, with gradual underflow.
- **Walking skeleton, binary → ℝ, all n:** stated in AlphaProof's trusted `subroutine_ok`.
- **All-n T1 of a NEON loop with vector `FADD`** over the extended semantics (review-requested spike).
- **Flagship model-level contract** for all n: coverage, exact depth bound, accuracy, special values.
- **Mutation:** 6 mutants, each killed by a Lean proof.

Hardware, all with 0 mismatches (CPU per run corrected in round 2; this entry first said "N2 runner"
for all):
- FP cosim: 4·10^7 cases (run 50702303017, Neoverse-N2).
- Data-path cosim: 2.01·10^7 cases over 12 programs, including the SVE128 tail loop (run 50705352114,
  Neoverse-V3; first logged as 2.1·10^7).
- L1 conformance at `level_power = 5`: 16 cases, 326,031,569 elements (run 50704564773, Neoverse-N2;
  first logged as 4.6·10^8).

Open: the flagship binary T1 (`VisT1`, Phase 2+). See `reports/phase1.md` §6.

## 2026-12-21 — Phase 1 work (continuation of the VM session)

**Plan:** tasks/PHASE0_1.md §5. Items ran as parallel subagents; the orchestrator integrated,
committed and ran the ARM experiments. After the Phase 0 Fable review, I added:
- a vector-`FADD` T1 spike;
- data-path cosim;
- trusted-form statements;
- `level_power = 5` conformance.

**Per-item cost:**

| Item | Wall | Attempts | Tokens | Peak RSS | Notes |
|---|---|---|---|---|---|
| ISA extension and FP cosim | 1.3 h | 7 Lean, 4 C | 0.3 M | 9.8 GB | a monolithic `decide` over 32,768 encodings timed out at 26 GB; split by Rd |
| Data-path cosim | ~1 h | – | 0.3 M | 0.9 GB | added a 5 s alarm after a hanging mutant |
| Generic T2 | 0.25 h | 6 | 0.12 M | 4.9 GB | |
| Walking skeleton and mutants | 0.35 h | ~35 | 0.3 M | 4.7 GB | went beyond the brief: trusted `subroutine_ok` form via ProofLib adequacy |
| Flagship contract | 2.5 h | ~21 | 0.25 M | 4.7 GB | `maxRecDepth` quirk with `ovfThreshold32`; fixed with `local irreducible` |
| `vsum` spike (T1 over `StepExt`) | 1.7 h | ~145 | ~0.7 M | 2.4 GB | route (b), ProofLib generic over `StepExt`, judged not viable; route (a), segment-and-glue, works |
| Vector bridge corollaries (orchestrator) | 0.3 h | ~8 | – | 4 GB | `rw` on a let-bound statement hit max recursion; restated with explicit equations |

**What failed and why:**
- ProofLib's stepper cannot be reused over `StepExt` directly, because `ExecAt` appears in negative
  position in `Reaches`.
- Large `decide +kernel` proofs blow memory, so they are split.
- **Finding:** clang and GCC commute some floating-point additions. A source-order model is wrong for
  NaN payloads. Hardware confirms this for torch: 123,701 of 1,045,293 cases (corrected 2026-12-21; first written as 263).


## Phase 0 summary (2026-12-21): **GO**, continued to Phase 1 automatically

Report: `reports/phase0.md`. All of G1–G4 hold; no stop rule fired.

- **Rounding bridge:** fully proved for binary32 `fpAdd .RNE`:
  - R1: exact RNE of the real sum, overflow, and finite-iff;
  - R2: relative error ≤ 2⁻²⁴ with no absolute term;
  - R3: special values, bit-exact.
- **T1 proved on real `.o` bytes** with ProofLib for:
  - scalar `add`;
  - the 1-accumulator `sum` for all n;
  - two recompiled variants (repair demo).
- **Flagship:** SVE128 variant of `vectorized_inner_sum` (`0x33dc3b0`, 369 instructions). It needs
  two forms AlphaProof lacks: vector `FADD .4S` and SVE `FADDA`. FPCR = 0 is confirmed on hardware.
- **L1 schedule model:** 0 mismatches against `torch.sum` on the ARM runner (run 50699988780,
  Neoverse-V3; first logged as N2), over 1,045,293 cases,
  for both SVE128 and DEFAULT, NaN payloads included.

## 2026-12-21 — Phase 0 and Phase 1 session on the VM (orchestrator plus parallel subagents)

**Plan:** tasks/PHASE0_1.md. Phase 0 items 0.1–0.5 ran as parallel subagents; the orchestrator
integrates, commits, pushes and runs ARM experiments.

**Infrastructure:**
- Added ProofLib (`prooflib-arm64`) as a path dependency. Build: 10 min 20 s, 5.6 GB peak.
- The axiom audit moved to a build-time module (`ci/AxiomAuditBuild.lean`), because standalone
  `importModules` cannot resolve `ProofLib.*`, which is split across two packages. Checked to fail on an
  injected `sorry`.
- CI Lean job: still green with ProofLib built inside it.

**Per-item cost** (wall-clock, attempts, approximate tokens):

| Item | Wall | Attempts | Tokens | Peak RSS | Notes |
|---|---|---|---|---|---|
| 0.1 novelty | 1.5 h | – | 0.17 M | – | S1 does not fire; claim narrowed |
| 0.2 wheel recon | 1 h | – | 0.24 M | 0.85 GB | 1673 distinct instruction words run through `decode`/`execInstPure` |
| 0.3 rounding bridge | 0.5 h | ~40 builds | 0.35 M | 3.8 GB | FloatLib does not build wholesale on 4.36; not needed |
| 0.4a T1 `add` | 3 min | 3 | 10 k | 2.3 GB | |
| 0.4b T1 `sum`, all n | 5 min | 9 | 35 k | 2.3 GB | |
| 0.4c repair, unroll2 | 4.5 min | ~18 | 45 k | 2.4 GB | |
| 0.4c repair, `-mcpu=neoverse-n2` | 6.7 min | ~16 | 70 k | 2.4 GB | negative-offset workaround |
| 0.5 L1 model and conformance | 0.9 h | model 1, generator 3 | 0.23 M | 1.4 GB | hardware: 0 mismatches |
| 1.3 generic T2 (started early) | 0.25 h | 3 + 3 | 0.12 M | 4.9 GB (19.8 GB on a failed `decide`) | |

**What failed and why:**
- `decide +kernel` on a ∀ over a list hit the kernel deterministic timeout at 19.8 GB; replaced by a
  case split.
- ProofLib's stepper leaves `x + ofNat(2^64 − 8)` un-normalised; worked around with buffer splitting.
- A pip fallback in the conformance script installed torch into `~/.local` on the VM. It was
  uninstalled, and the fallback now runs only when `$CI` is set.
- FloatLib does not build on 4.36 because of Batteries/Mathlib API drift.


## 2026-12-20/21 — planning and week-0 setup

- Plan: read PLAN.md; two review rounds with Fable and Astra (`reports/reviews/`); revised plan in
  `OPERATING_PLAN.md` (proof-driven development framing, `torch.sum` flagship, no owned ARM machine).
- Setup: Lean 4.36.0 + Mathlib v4.36.0 + AlphaProof Code (submodule, af5086e) build together on x86
  WSL2 (first build 2 min, 1.8 GB peak RSS with the Mathlib cache).
- Axiom audit (allowlist) verified on a negative test: rejects `sorryAx` and the generated
  `…._native.native_decide.ax_1_1` axiom.
- Found: `decide` cannot find `Decidable` for `=` on `BitVec fpFormat32.width` against a `BitVec 32`
  literal; stating results via `toNat` works.
- FADD binary32 cosim harness: model expectations for 20,729 cases (729 directed + 20,000 seeded random)
  generated in < 1 s on x86; hardware comparison runs on the GitHub ARM runner.
- Cost: not tracked for this session (setup only).

## 2026-12-21 — VM and first hardware cosim

- VM: x86-64 AMD EPYC Genoa, 64 vCPU, 251 GB RAM, 2 TB, Ubuntu 24.04. Not ARM: Lean and proof agents
  run there; ARM execution comes from GitHub `ubuntu-24.04-arm` runners (and QEMU for smoke tests).
  Clean build on the VM: 1m09s, 1.9 GB peak RSS.
- FADD binary32 cosim, 20,729 cases, result bits and FPSR[7:0]:
  - real hardware (GitHub runner, Arm Neoverse-N2, SVE): **0 mismatches** with the model.
  - QEMU 8 user-mode on the VM: 0 mismatches.
- **Finding for Phase 0:** PyTorch 2.16.0+cpu (aarch64 wheel, GCC 13.3) reports CPU capability
  `SVE128` on Neoverse-N2, not `DEFAULT`. The kernel variant that runs on current Arm servers may use SVE
  instructions rather than NEON, so the Phase-0 wheel disassembly must cover the SVE128 variant of
  `SumKernel.cpp` and check AlphaProof's SVE support (it has `SveEvalFp`).
