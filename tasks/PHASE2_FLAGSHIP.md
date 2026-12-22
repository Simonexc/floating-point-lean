# Phase 2: prove the flagship T1 for the pinned binary

**Authority:** `reports/decisions/2026-12-22-checkpoint2.md`. The owner approved `VisT1V2_SVE128` as written and funded Phase 2 (about 18 h, range 11–28 h).

**Goal.** An unconditional theorem `VisT1V2_SVE128 pinnedCode`, where `pinnedCode` is the 0x5c4 bytes at 0x33dc3b0 of the pinned wheel. Its corollary is the binary contract v2.2 for the same bytes, through `visContractV2_2_SVE128_of_visT1V2`.

**Start from:** `skeleton_open : RegionFactsOpen code → CodeWords code → VisT1V2_SVE128 code` (`lean/FPLean/Spikes/Integration/Open.lean`), with 18 open fields (269 instructions) sized in `reports/phase2_estimate.md` §8.3.

## Rules
- PLAN.md §2 and stop rules S1–S5 apply. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, new axiom, `native_decide` or `implemented_by`. No new trusted assumption.
- `VisT1V2_SVE128` and everything it is stated in terms of are frozen. If one of them needs to change, that is an S5 stop, even though CI does not enforce it yet.
- `RegionFactsOpen` fields are internal and may be restated if one is false or badly shaped. The skeleton must still close, the field must stay local to its region, and every restatement is listed in the report with its reason.
- Out of scope: `row_sum`, the first-return corollary, the DEFAULT binary, T2.
- Budget: stop and report if the total agent time (all agents added up) reaches 28 h, or if a single field takes more than twice the top of its §8.3 range.
- Push only to `vm/work`, never force-push. Small commits. Commit messages carry no attribution trailer, no mention of AI and no reviewer names.

## Items
1. **Statement files (first; push it on its own).** The approved-file check compares whole files, so approved and proposed declarations must live apart.
   - Compute the FPLean closure of `VisT1V2_SVE128` in Lean, as was done for Checkpoint 1.
   - Move declarations, with names, types and bodies unchanged, so that this closure sits in files that hold nothing else. `VisT1V2_DEFAULT`, `visStackDEFAULT`, the `VisContract*` family, `fpsrExcMask` and `FpsrPost` go in files that stay PROPOSED.
   - Give the approved files the header `APPROVED (CP2, …)`, and extend `ci/approved_statements.txt` and the approved-declarations check. `APPROVED_REF` stays `approved/cp1` until the owner has `approved/cp2` created.
   - Show that no type changed: `ci/required_types.sha256` is byte-identical for existing entries, and the type of `VisT1V2_SVE128` is the same before and after. Correct the stale PROPOSED labels for this one statement.
   - Push, get green CI, and note the commit in LOG.md as the candidate for `approved/cp2`. Do not wait for the ref: continue with item 2.
2. **Shared kit.** Before splitting the work, put in one place what several fields need: the store kit for `stp`/`str` of x, d and q registers with `sp` write-back; zeroing runs; the parametrised 8-accumulator loop; and the scalar-ALU stepping rules. Build it, then treat it as read-only while item 3 runs.
3. **The 18 fields, in parallel.** Use up to five subagents, one per stream, each with its own files under `lean/FPLean/Kernels/TorchSum/Proofs/SVE128/`:

   | Stream | Fields | Instr. |
   |---|---|---|
   | A | `pro1`, `pro2`, `sideLp` | 55 |
   | B | `pro3`, `sideSmallN`, `sideNoBlk` | 87 |
   | C | `left1`, `left2`, `left3`, `leftLoop`, `sideNoLeft`, `sideNoVt` | 46 |
   | D | `comb2`, `vtLoop`, `vtIdx`, `fold` | 45 |
   | E | `sveTail`, `store` | 36 |

   - Subagents edit only their own files and commit nothing. They check with `lake env lean <file>`, which writes no build output. Only the lead runs `lake build`, edits shared files and commits.
   - A stream that needs a kit change or a restated field asks the lead.
   - Each field starts with a check of its statement against the `.raw.s`. A field found false is reported at once, since other streams may have the same fault.
   - Commit each field as it closes, with its axiom check.
4. **Pinned bytes.** Define `pinnedCode` as a literal and prove `CodeWords pinnedCode` in the kernel (`decide` or `rfl`). Add a CI check that the literal equals the bytes in the wheel, tied to `kernels/torch_sum/wheel/bytes.sha256`, with a negative fixture (one changed byte must fail).
5. **Final theorems.** State and prove `VisT1V2_SVE128 pinnedCode` and the contract corollary, with no hypotheses left. Add both to `ci/audit_required.txt` and the type hashes. Add a machine-checked witness that the entry hypotheses can be met for `pinnedCode` at one small n, reusing `Proofs/RealisableV2.lean` where it applies. If the witness does not fit in 1.5 h, say so and leave it open.
6. **Close.** Update `reports/phase2_estimate.md` (actual against estimated, per field), TRUSTED.md where it describes coverage, and LOG.md (agent time per stream and wall-clock time, from timestamps). Get green CI including `approved-statements`. Then stop with a summary: what is proved, restated fields, costs, what remains trusted, and any owner decisions. Do not claim Phase 2 complete: independent review comes next.

**Keep commands short.** Run independent builds and gates at the same time where memory allows (about 5 GB per Lean process) rather than one after another. Do not skip any gate to save time.
