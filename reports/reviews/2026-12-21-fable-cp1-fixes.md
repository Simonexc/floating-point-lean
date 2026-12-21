# Fable review — CP1 corrections pass (`bec2c8e..4e57c3c`)

An independent Claude Fable agent, prompted with "do not flatter", reviewed the diff of the
corrections pass (tasks/CP1_FIXES.md item 7). Its report is reproduced below as delivered, apart
from whitespace. The response is in `reports/phase1.md` §9.

## Verdict

**Accept the pass with corrections; no blocker found.** The Lean side holds: the v2 statements are
not vacuous, the v2 ⇒ v1 theorems exist with usable types, and the audit result is reproducible.
Four things are overstated: the report (one Astra item still unfixed in place, plus stale sections),
the "cannot go stale" binding, the "every gate failed" self-test, and the 5–8 agent-day estimate.
There was no completed green CI run on HEAD when I reviewed.

## Major

**M1. Astra S2 (second bullet) is still unfixed where it was flagged.**
- `reports/phase1.md:36` still prints the unrestricted chain `≤ ((1+u)^h − 1)·Σ|xᵢ| ≤ γ_h·Σ|xᵢ|`
  "for any summation tree". It omits finite leaves, no overflow, and `h·u < 1` for the γ step.
- `reports/phase1.md:37` still says v1 is "Proved, for all n … ≤ γ_{n−1}" with no caveat in that
  row; the empty domain for n ≥ 2^24+1 is mentioned only in the next row.
- Stale text contradicts §9:
  - `:244–259` lists as "still open" items this pass closed (judgment unification, T-6 split,
    TRUSTED rows, SVE spike, 10^7 per form).
  - `:160–161` describes the v1 FPSR policy as the open decision.
  - `:197–203` numbers the decisions 1, 2, 3, 5, 4.

**M2. The model binding is weaker than "cannot go stale" (`ci/model_hash.py:13`,
`reports/phase1.md:278`).**
- `ci/check_model_binding.sh:106–112` compares the recomputed hash with a `model-hash` header line
  inside the same expectation file. Nothing ties that line to the digests below it.
- Editing the model plus that one line, without regenerating, passes unless the change shows up in
  the sample: chunk 0 and the last chunk of each form or program, and 20,205 of 1,045,293 torch
  cases (`:121–154`).
- That is 2 of 100 chunks; chunk 0 does hold the directed cases, which helps.
- Not hashed: `lakefile.toml` (exe roots), `tests/fp_cosim/params.sh`, `hw.c`/`phw.c`.
- `FP_COSIM_N` and `FP_COSIM_FORMS` are env-overridable (`params.sh`), and `ci/arm/fp_cosim.sh`
  never checks them against the header's "10000000 cases per form". Shrinking N or dropping a form
  passes silently.
- The import parser (`model_hash.py:35–48`) stops at the first `/-` or non-`import` line. A file
  with a block comment before its imports, or using `public import`, truncates the closure silently.
  Today's closures are correct: I compared them with an independent scan, and all three recorded
  hashes match.
- Fix: say "bound by a recorded hash plus a sample", or regenerate everything in CI (26 min at 40
  jobs per LOG).

**M3. The self-test shows the gates are alive, not that "every gate failed" for the stated reason
(`reports/phase1.md:96,278`).**
- `plant_run50779743107.txt` archives step conclusions only. The Lean `Build` step also failed, and
  no log excerpt attributes the audit, lint, statement or binding failures to their plants.
- The digest plants are all at chunk 0 or line 100, exactly what the sampler regenerates. The
  model-side plant is a comment, so it exercises only the hash.
- Not exercised: a semantic model change, a stale unsampled chunk with a refreshed hash, or a
  `sorry` in an imported module in the full audit (only the isolated fixtures cover that).

**M4. No completed green CI on the final tree.**
- GitHub API at review time: run 50784696396 (HEAD `4e57c3c`) was in progress. Run 50779957057 (the
  revert `fc2cbe8`) had the ARM job green on N2 and the Lean job still in the binding step.
- The two archived passing runs are for `e065f6c` (V3) and `934026e` (N2), both before the plant and
  revert.
- Record the HEAD run before asking for approval.

**M5. The 5–8 agent-day estimate has a defensible floor, not a defensible range
(`sve_spike.md:195–252`, `phase1.md:148`).**
- The floor is measured: 17 lines per instruction × 369 instructions ≈ 11 h, from one
  56-instruction spike.
- The dominant terms are unmeasured guesses: cascade invariant 15–25 h, 72 FADD crossings 8–12 h.
  The document itself says it "could still be badly wrong" (`:248`).
- Its own cross-check (1,000–2,000 builds at 15–25 per hour) gives 40–133 h, and the text says
  "50–80 h" (`:238`). Neither matches the 40–65 h headline.
- Present it as "≥ 5 agent-days, upper bound unknown until spikes (i) and (ii)".
- For decision 3: the 72 crossings are a cost of route (a) only. The alternative (patched vendor
  decoder) is never costed.

## Minor

- **"v2 ⇒ v1 at both levels" is loose at model level** (`contract_v2.md:142`).
  `modelContractV1_of_V2` concludes four of `ModelContract`'s six conjuncts, not `ModelContract v`.
  Coverage and depth moved to `ScheduleCertifiesV2`, which is proved separately and disclosed in row
  2 of that table (`:128`). The theorem name and the "both levels" line overstate.
- **"v1 is kept unchanged"** (`SpecV2.lean:12`). `Spec.lean` and `VSum/Spec.lean` were edited: the
  `subroutineOkExt` definition moved out and a docstring was narrowed. This is semantically
  neutral, but `ci/statements.sha256` was created in the same pass, so no gate saw it.
- **The statement gate is a tripwire.** `ci/check_statements.sh` compares against a file any commit
  can regenerate with `--update`, with no comparison to the base branch. The script describes itself
  honestly as a stand-in. `ci/approved_axioms.txt` and `ci/audit_required.txt` are not covered.
- **Audit residue** (`ci/AxiomAuditLib.lean`):
  - `readNames` returns `[]` for a missing file (`:27–32`), so deleting `audit_required.txt`
    silently disables the headline check.
  - There is no kernel re-check. Neither audit nor lint catches `set_option debug.skipKernelTC` or
    metaprogrammed declarations.
  - The lint's `axiom` regex needs the colon on the same line (`ci/lint.sh:10`); the audit covers
    this.
  - Only `thmInfo` is checked directly. I checked all 720 defs in `FPLean.*` separately and none
    carries an extra axiom.
- **The torch gate does not assert the `auto` run used SVE128**
  (`ci/arm/torch_sum_conformance.sh:55–68`). On a CPU with SVE but no BF16, both runs would be
  DEFAULT and the gate would pass.
- **`tools/checks/no_trap_insns.sh` is not in CI**, though TRUSTED.md T-4 cites it as "checked by
  script". It passes locally.
- **Brief item 6 asked for "VL and P preservation".** Only VL is proved. P is not preserved across
  SVC, and the block re-derives P0 with its own `whilelo`, which is sound for this tail.
  `sve_spike.md` discloses this; `phase1.md` §9 row S5 does not flag the deviation.
- **"Closed the risk" is too strong** (`phase1.md:144`).
  - `segment_then_tail` and `tail_then_segment` are generic composition lemmas. Nothing
    instantiates a real prefix → tail → suffix chain (no uses outside `Reentry.lean` and the axiom
    check).
  - The remainder ≤ 7 exit invariant and the `ptsTo` split are still open.
- **`visMaxN = 2^61`** stays in the statement although the effective domain is n ≤ 2^46
  (`SpecV2.lean:200–206`). The "n < 2^46" refinement is not formalised; this is disclosed.

## Statement checks that passed

- **Import closure.** `SpecV2.lean` reaches only `Trusted/Judgment`, `Trusted/ISAExt`,
  `Bridge/SpecFAdd32`, `Lemmas/SumTree`, plus vendor and Mathlib. It does not reach
  `Schedule.lean`. `refDepthD_eq_depthD` is `rfl`.
- **FPSR mask.** `fpsrExcMask` evaluates to `0x1D`. The vendor bits are IOC 0x01, OFC 0x04, UFC
  0x08, IXC 0x10; DZC 0x02 and IDC 0x80 are excluded. `FpsrPost` requires `f &&& ~~~mask = 0`.
- **Special values (`SpecialPost`).**
  - Never a signalling NaN out; a quiet NaN whenever any NaN is in.
  - All-signed-zero inputs give a zero, and `+0` when `o = +0`.
  - The ∞-sign clause is conditional on a no-overflow bound for the finite parts.
  - Witnesses `infClause_nonvacuous` and `accuracyV2_nonvacuous_554` have substantive types.
- **Safety is unconditional.** `VisContractWith` has no admissibility hypothesis outside the
  judgment. It is vacuous for n < 4 by precondition; this is disclosed (`visSpec_vacuous`).
- **Types and axioms.** `#check` and `#print axioms` give `[propext, Classical.choice, Quot.sound]`
  for all of these:
  - `visContract_of_visContractV2 : V2.VisContractV2_SVE128 code → VisContract code`
  - `skeleton_v1_of_v2 : SkeletonSumTrustedV2 → SkeletonSumTrusted`
  - `visContractV2_of_visT1V2`
  - `torchSumContractV2_neonWheel`
  - `sveTailBlock`
  - `tail_then_segment`
- **Disassembly.** `x1`/`x2` are only added to row pointers (`0x33dc7d0`, `7d8`, `80c`). The store
  sequence is `ldr s3,[x14]` … `fadd s0,s3,s0` … `str s0,[x14]`, so `*out` is the first operand.
- **Depth numbers.** `#eval` gives D(2^31) = 461, D(2,139,095,071) = 463, D(4) = 15,
  bound(4) = 66, D(2^24+31) = 192, D(2^24+32) = 125.

## Gate checks that passed

- **Audit.** `lake build AxiomAuditBuild` reports 2,091 theorems and 0 violations. My own scan over
  `FPLean.*` modules found 2,091 theorems, 720 defs, 0 axioms and 0 opaques.
- **Lint and statement gate.** `ci/lint.sh` and `ci/check_statements.sh` pass (22 files).
- **Comparator.** `compare_sum.py` exits 1 on a truncated torch file, counts a malformed line, and
  classes NaN sign and quiet-bit differences separately. The counts 14,625 + 55,413 = 70,038 match
  Astra.
- **Failure propagation.**
  - `arm_experiments.sh` accumulates a status across gates.
  - The CI steps use `shell: bash`, so pipefail applies through `tee`.
  - `continue-on-error` remains only on the informational probe.
  - A missing digest line yields GEN-DIFF, which fails.
- **Process rules.** No co-author or AI mentions in the 12 commits. `origin/main` is untouched;
  `vm/work` is at `4e57c3c`. All statement files carry the PROPOSED header.

## Not verified

- Per-step logs of the planted run and the final HEAD CI result.
- Hardware digests: I did not rerun the cosim or regenerate the 10^7-case expectations.
- The proofs' internals beyond types and axioms (`Block.lean`, `VlPreserve.lean`, `SpecialV2.lean`).
- T-6a–f source-line citations, and whether `VisT1V2` is true of the wheel beyond the spot checks
  above.
- `lake lean` rebuilt about ten already-built TorchSum modules under `.lake/build` during my checks;
  no source file was touched. Scratch files are in `.lake/work/fable_cp1/`.
