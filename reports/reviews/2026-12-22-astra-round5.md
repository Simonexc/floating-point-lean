# ANOTHER FIX ROUND NEEDED

**One narrow CI blocker.** All original B13–B15 reproductions are fixed. A remaining dependency-list failure can still suppress required full regeneration. No theorem weakening, new trusted assumption or flagship proof defect found. I would end the loop after fixing that one gate.

Reviewed `8288da0..f093cce`. Below, `T` = `lean/FPLean/Kernels/TorchSum`, `R` = `reports/phase1.md`, `C` = `reports/phase1/contract_v2.md`.

## Resolution table

| Round-4 finding | Verdict | Evidence |
|---|---|---|
| B13 — individual dependency queries | **RESOLVED** | `ci/model_deps_changed.sh:24–29`. Independently failing each of the three queries selects full regeneration. |
| B13 — bare-newline imports, N4 | **RESOLVED** | `ci/model_hash.py:55–102`. Both original imports parsed. Unicode and guillemet imports rejected. All three current hashes match. |
| B13 — shortened enumeration | **RESOLVED** | `ci/check_model_binding.sh:79–107`. Shard 9 expects 144 jobs. Failing `fadd_4s` or enumerating seven instead of eight chunks fails before workers run. |
| B13 — overall fail-closed selection | **PARTIAL** | New B16 below. |
| B14 — wheel controls | **RESOLVED** | `ci/arm/neg_control.sh:9–15`, `ci/arm/torch_sum_conformance.sh:40–54`. All three reject `true` and unrelated failures. Actual ARM diagnostic regression caught. |
| B14 — historical evidence | **RESOLVED** | `TRUSTED.md:22,74`, round-3 `gate_selftest.txt:64–69` explicitly retract the vacuous evidence. |
| B15.1 — FPSR | **RESOLVED** | Lean evaluation gives `0x1D` and `0x15`. `T/Proofs/ContractV2_2Scope.lean:132–136`. Old `0x19` occurrences were comments only. |
| B15.2 — infinity scope | **RESOLVED** | `T/SpecV2_2.lean:38–47`, `T/Proofs/ContractV2_2Scope.lean:40–124`. Counterexample proved, independently reproduced. |
| B15.3, N2 — variant scope | **RESOLVED** | `T/Proofs/ContractV2_2.lean:185–194,228–251`, `R:238–242`. Neon family, general `o` on nonempty calls, model contract at `+0`. |
| First-return prerequisites | **PARTIAL** | `R:258–288`. Both requested lemmas and substantive conditions included. One detail below. |
| Decoder fallback, N8 | **RESOLVED** | `tools/checks/aarch64_words.py:128–141`. Mock `deadbeef` with `.word`, `.long`, `.byte`, `.inst` or no mnemonic rejected. |
| Axiom lint, N3 | **RESOLVED** | `ci/lint_axioms.py:8,27–51`. Lean accepts all five original examples and lint rejects them. Separate residual below. |
| STATUS headers | **RESOLVED** | All five files have the required first line. `ci/check_statements.sh:21–26` enforces it. |
| Marker provenance | **RESOLVED** | `ci/model_deps_changed.sh:39–46`, `.github/workflows/ci.yml:96–102`. Mismatched marker ignored. Authority explicitly left to owner. |
| N1 — unwired v2.2 | **RESOLVED** | `lean/FPLean.lean:42–46`, `ci/audit_required.txt:65–83`, statement hashes. False paragraph removed. |
| N5 — external pins | **RESOLVED** | `ci/statements.sha256:2,7–9,48`. Independently verified all 48 entries, including gitlink. |
| N6 — stale binding comment | **RESOLVED** | `ci/check_model_binding.sh:11–19`. |
| N7 — cross-references | **RESOLVED** | `R:297,307`, `C:233–273`. |
| N9 — versions | **RESOLVED** | `VERSIONS.md:22–26`, `tools/versions.sh:23–30`. Wheel and library hashes match. CI installed binutils 2.42. |
| N10 — missing runs | **RESOLVED** | `R:558–559`. Both archived runs matched. |
| N11 — primitive projection traversal | **NOT RESOLVED** | The original finding itself was mistaken. §12 repeats it. See note below. |
| Root-path wording | **RESOLVED** | `T/Proofs/SpecialV2_1.lean:11–12`, `C:307–308`. |
| Rattle qualifications | **RESOLVED** | `reports/phase0/novelty.md:235–261`. Flagship remains a target. Termination and convergence conditions separated. |
| R3-2/R3-3 labels | **RESOLVED** | `R:523,525`. |
| §7 corrections | **PARTIAL** | All decision categories present, decision 14 retired, both reviews represented. Minor qualifications below. |

| Brief item | Verdict |
|---|---|
| 1. Fail-closed model binding and fixtures | **PARTIAL** — B16 |
| 2. Wheel negative controls | **RESOLVED** |
| 3. Contract descriptions | **RESOLVED** |
| 4. Decoder, lint, headers, external pins, markers | **RESOLVED** as briefed |
| 5. Text corrections | **RESOLVED** |
| 6. Owner decisions | **PARTIAL** — minor prerequisite wording |
| 7. Self-test and close | **RESOLVED** — plant reverted exactly, HEAD green, costs logged, no Phase 2 work |

## CI verification

| Commit | Run | Independently checked |
|---|---|---|
| `f093cce` | [50917829897](https://github.com/Simonexc/floating-point-lean/actions/runs/50917829897) | Green, N2. 2,329 theorems, 875 other declarations, 739 closure constants, zero violations, 81 types, 48 recorded files. Full regeneration correctly skipped. |
| `bea3c70` | [50911538598](https://github.com/Simonexc/floating-point-lean/actions/runs/50911538598) | Green, N2. Tree identical to `9ceb6d5`. |
| `a5a0712` | [50906904484](https://github.com/Simonexc/floating-point-lean/actions/runs/50906904484) | Red, N2. Fast binding and all 12 shards reject the changed hash. Lint, STATUS and wheel-control failures confirmed. Marker skipped. |
| `9ceb6d5` | [50896348953](https://github.com/Simonexc/floating-point-lean/actions/runs/50896348953) | Green, N2. All 12 shard logs checked. 1,800 distinct correctly assigned chunks, 1,045,293 torch cases, genuine marker. |

The plant's missing STATUS header stops the statement gate before its external-pin comparison. Independently reproduced the external-pin rejection with the header restored in memory.

Matched archived scalar outputs, all 1,800 digest pairs and both decompressed torch streams on these four runs and both `8288da0` runs. Recomputed all five listing hashes and contiguous ranges covering 2,757 words.

## New findings

### Blocker — AGENT-FIXABLE

**B16 — Dependency-list sorting still fails open.**

`ci/model_deps_changed.sh:36`

```bash
mapfile -t files < <(sort -u "$tmp")
```

`mapfile` loses the process substitution's exit status. The nonempty-list check accepts partial output.

I injected a `sort` that emits the first ten sorted paths and exits 3. Replaying the current selector against actual historical Git trees gave:

| Comparison | Normal | Partial `sort`, exit 3 |
|---|---|---|
| `2f7eb54` → `ac7a8df` | `true` | **`false`** |
| `9ceb6d5` → `a5a0712` | `true` | **`false`** |

The first comparison is especially relevant. Its only model dependency change is the stale `fadd_4s` digest for chunk 57, outside that commit's fast sample.

This contradicts `R:343–345,569` and can incorrectly suppress full regeneration under the same fault-injection standard as B13.

**Minimal fix:** remove the unnecessary sort and read the complete recorded list directly, checking `mapfile`'s status. Duplicate Git path arguments are harmless. Verified this approach in memory against the stale-digest plant. Add one partial-output failure fixture.

### Should-fix — AGENT-FIXABLE, nonblocking

- **Shard membership.** `ci/check_model_binding.sh:88–99`. Counts and ranges are checked, uniqueness and shard membership are not. Replacing chunk 57 with a second 45 still yielded 144 accepted jobs. This requires an incorrectly functioning successful enumerator. Actual CI membership was correct. A simple arithmetic progression check would close it.
- **First-return precision.** `R:267–271`. The vendor lemma also explicitly requires `ElfCodeLoaded img s0.mem`, `Returned` and an existing `Steps` execution (`NoSvcTrace.lean:2152–2161`). The sentinel is established inside its proof. The flagship's `VisCodeAt` (`T/SpecV2.lean:235–239`) alone does not establish full ELF loading. State this when describing the port. The closer sentinel lemma is cited correctly.

### Notes — AGENT-FIXABLE

- **N11 is a false alarm.** `R:581`, `LOG.md:20–21`. Lean 4.36's `Lean/Util/FoldConsts.lean:41,52–56` explicitly visits `.proj`'s structure name. Evaluating `(Expr.proj \`Foo 0 (.bvar 0)).getUsedConstants` returned `#[\`Foo]`. Remove the claimed limitation. No audit change needed.
- **Residual lexical lint escape.** `ci/lint_axioms.py:47–51`. Lean accepts `def «"» := 0` followed by `axiom foo : False`. Lint returns success because the quotation mark inside the escaped identifier starts a supposed string. The authoritative `FPLean.*` audit still rejects such axioms (`ci/AxiomAuditLib.lean:66–78`). Acceptable as a documented lexical limitation.
- **Counts and attribution.** `R:27,564–565` retains 77 headline types and says two small theorems were added. HEAD requires 81 types. The new proof file contains five named theorems, four newly required. `TRUSTED.md:22` also retains the historical round-3 hold wording.
- **Fixture diagnostics.** `ci/gate_fixtures/run.sh:8,109–113` accepts any failure for enumeration fixtures. Checking the intended diagnostic would make future regressions easier to distinguish from unrelated failures.

## AGENT-FIXABLE list

1. **Blocking:** B16 only. Remove unchecked sorting and add a regression fixture.
2. **Should-fix:** exact shard membership and the first-return prerequisite wording.
3. **Notes:** retract N11, qualify lexical lint, refresh counts and fixture diagnostics.

Only B16 warrants another fix round. The others can accompany it or be accepted as notes.

## OWNER DECISIONS — review of §7

**Complete in substance.** No missing major owner decision. No gate implementation defect should be delegated to the owner.

| § | Recommendation |
|---|---|
| 1. Model contract | Approve v2.2. Accept its sufficient condition for CP1. Revisit stronger coverage only if needed. Explicitly retain the no-NaN, single-infinity-sign premise in 1a. |
| 2. Accuracy | Freeze `refDepthD`. Independently evaluated `D(4) = 15`, `D(2³¹) = 461`. |
| 3. Judgment | Accept eventual outcome for CP1 evidence. Target 3a(iii) under explicit sentinel and preservation hypotheses. A non-executable LR restricts the corollary's applicability to real callers. Keep confinement and actual `ret` separate. |
| 4. Binary statements | Hold approval. General `o`, `4 ≤ n < 2⁶¹`, separate short-input work. Keep the 48-bit bound derived. |
| 5. FPSR | Exact versioned T1, contract mask **`0x15`**. Defer admissible-input IOC/OFC exclusion. |
| 6. Trusted rows | Confirm CP0 baseline. Approve T-3 narrowly, T-5 for spikes, T-7 as hypothesis, T-4/T-8 subject to §3. **Approve T-11 now.** Keep T-6a–f, T-9 and T-10 proposed. |
| 7. T1 route | Conditional segment-and-glue. |
| 8. Budget | Fund only the two proposed spikes, then re-estimate. |
| 9. Scope | Approve pinned wheel, single-thread contiguous 1-D binary32, FPCR=0, enabled non-streaming SVE128 at VL128, separate DEFAULT. |
| 10. Skeleton | Approve v2 and conditional γ. Retain `SumT1Trusted`. |
| 11. Other statements | Approve bridge, generic T2, versioned schedule, certificate and statement inputs. Treat both trusted-form spikes as evidence. |
| 12. Model binding | Approve policy after B16. Protect marker creation and updates. Target equality alone does not establish provenance. |
| 13. Statement gate | Approve protected-ref comparison. Owner controls authority, agent implements the comparator. Protect both ref classes with appropriate writers. |

Decision 14 was correctly dropped.

**Verification limits:** No full Lake build or file modifications. Lean reproductions used stdin and the matching pinned vendor build. Shell fault injection used in-memory scratch storage. Decoder tests used mocked disassembler output alongside actual CI logs. The wheel was not downloaded locally.
