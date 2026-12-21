# ANOTHER FIX ROUND NEEDED

**Short round.** The Lean proofs hold up. No existing theorem appears weakened. Three substantive blockers remain in CI and the advertised contract. No further flagship proof work is needed for CP1.

Reviewed `78a1f30..8288da0`. Below, `T` = `lean/FPLean/Kernels/TorchSum`, `R` = `reports/phase1.md`, `C` = `reports/phase1/contract_v2.md`.

## Resolution table

| Round-3 finding | Verdict | Evidence / residual |
|---|---|---|
| B8 / R3-1 | **RESOLVED** | Repository grep confirms corrected eventual-outcome wording. `R:56,405`, `T/Spec.lean:264–268`. |
| B9 | **PARTIAL** | Word masks, address coverage, manifest equality and pinned fresh installation work. Negative controls are ineffective. B14 below. |
| R3-3 | **RESOLVED** | Both disguised `d4000001` cases rejected. `tools/checks/aarch64_words.py:115–136`. |
| B10 / R3-2 | **PARTIAL** | Verified-commit comparison works in observed runs. Single dependency-query failures and valid multiline imports still escape. B13. |
| R3-4 | **RESOLVED** | Reproduced default truncation, complete printing with raised limit, and audit rejection under forced truncation. `ci/AxiomAuditLib.lean:86–90`. |
| B11 / R3-5 | **RESOLVED** | All named definitions pinned, transitive audit effective. `StatementInputs.lean:23–45`, `ci/AxiomAuditLib.lean:97–131`. Header-policy exception below. |
| B12 | **RESOLVED** | All four specific claims corrected. Checked generator, hardware harnesses, dispatch records and conformance code. `TRUSTED.md:47–74`. |
| S13 | **PARTIAL** | Requested example proved. Stronger sufficient condition proved. Literal universal claim remains too broad. B15. |
| S14 / Fable cosmetic notes | **PARTIAL** | Counts, T-10, T-11, run table, certificate and chain corrected. Stale statements remain. |
| S15 | **PARTIAL** | NaN qualification and general resource conditions correct. Ray-tracer termination qualification incomplete. |
| Axiom lint note | **PARTIAL** | Ordinary multiline and Unicode cases caught. Two valid syntax escapes remain. |
| STATUS exemption / missing wrappers | **PARTIAL** | Narrow exemption and all requested wrappers implemented. Five pinned dependency files still lack headers. |
| SVE composition note | **RESOLVED** | Limitations accurately disclosed. No further CP1 proof requested. |
| §7 corrections | **PARTIAL** | All requested decision categories present. Mask, infinity guarantee and first-return options need correction. |

| Fix brief | Verdict |
|---|---|
| 1. First-return wording | **RESOLVED** |
| 2. Fail-closed gates and plants | **PARTIAL** |
| 3. Pin headline meaning | **PARTIAL** — semantic protection works, literal STATUS requirement incomplete |
| 4. Infinity clause | **PARTIAL** — proved sufficient condition |
| 5. Evidence and reports | **PARTIAL** |
| 6. Owner decisions | **PARTIAL** |
| 7. Close | **RESOLVED** — green HEAD, costs logged, no Phase 2 work |

## CI verification

| Commit | Run | Independently checked |
|---|---|---|
| `8288da0` | [50883765961](https://github.com/Simonexc/floating-point-lean/actions/runs/50883765961) | Green, N2. 2,323 theorems, 875 other declarations, 739 closure constants, zero violations, 77 types, 43 recorded files. |
| `60dcf4b` | [50874609715](https://github.com/Simonexc/floating-point-lean/actions/runs/50874609715) | Green, N2. Tree identical to `2f7eb54`. Full regeneration correctly skipped. |
| `ac7a8df` | [50864202601](https://github.com/Simonexc/floating-point-lean/actions/runs/50864202601) | Red, N2. All four plants independently confirmed. Fast sample passes, shard 9 rejects chunk 57, marker skipped. |
| `2f7eb54` | [50854311414](https://github.com/Simonexc/floating-point-lean/actions/runs/50854311414) | Green, V3. All 12 shard logs checked. 1,800 distinct correctly assigned chunks and 1,045,293 torch cases. |

Independently matched archived scalar outputs, 1,800 input/output digest pairs and both decompressed torch streams against corrected expectations on all four runs. Recomputed all five listing hashes and contiguous ranges, covering 2,757 words.

The additional HEAD [run 50892729892](https://github.com/Simonexc/floating-point-lean/actions/runs/50892729892) was still running when checked.

## New findings

### Blockers — AGENT-FIXABLE

**B13 — Full-regeneration selection still fails open.**

- `ci/model_deps_changed.sh:16–26`. Injecting exit 3 into **only** the `CosimExt` dependency query produced `false`, exit 0, against verified HEAD. Bash suppresses `errexit` in the `files=$(deps) || ...` context. The other queries leave enough lines to pass the length heuristic. The fixture at `ci/gate_fixtures/run.sh:70–71` fails *all* queries and misses this.
- `ci/model_hash.py:57–63`. Lean 4.36 accepted `import\nLean\n`. The parser returned `[]`. Likewise `import\nFPLean.Trusted.ISAExt\n`. The fixture tests indented continuation only. A later change exclusively to such a dependency can escape both hashing and regeneration.
- `ci/check_model_binding.sh:73–88`. Injecting a `seq` failure for `fadd_4s` reduced shard 9 from 144 to 136 jobs without failing job enumeration. The success count compares against the shortened list itself.

Explicitly propagate each query and enumeration failure. Use a conservative source superset or Lean-derived imports. Check expected shard membership independently.

The original `git diff` exit-128 reproduction now correctly selects full regeneration. Generator/model nonzero exits are correctly rejected by the new binding workers.

**B14 — All three wheel negative controls are vacuous.**

`ci/arm/torch_sum_conformance.sh:41–51`. `neg` executes `"$@"` without shifting off the label. It tries to execute programs named `changed_word`, `missing_listing`, and `extra_listing`. Command-not-found counts as successful rejection.

Reproduced all three reporting rejection with `true` as the supposed checker. Consequently `TRUSTED.md:22,74` and `gate_selftest.txt:61–62` overstate the evidence.

Save the label, `shift`, execute the checker, and verify its expected failure diagnostic. The real manifest gate works independently. I reproduced missing-listing rejection in memory, and the plant confirms it on ARM.

**B15 — The owner is being offered incorrect contract guarantees.**

1. **FPSR mask.** `R:277,285–290,343`, `T/SpecV2_1.lean:40,98–99`, `C:294`. Both prior reviews missed this. The actual mask is **`0x15`**, not `0x19`.

   | Flag | Vendor value |
   |---|---:|
   | IOC | `0x01` |
   | OFC | `0x04` |
   | UFC | `0x08` |
   | IXC | `0x10` |

   `vendor/code-verification/arm64-semantics/Arm64/Trusted/ISA/State.lean:104–116`. Lean evaluation of the actual definitions returned 21. `0x19` permits underflow and excludes overflow. Correct the prose and recommendations. Preserve the proved definitions.

2. **Infinity scope.** `R:230–238,504`, `T/SpecV2_2.lean:15,54–60`, `C:349`. The budget test is sufficient, not necessary. Take `o = +0`, `x = [+∞, −maxFinite, +0, +0]`. Opposite-sign overflow is impossible under any addition tree. Nevertheless `(1+u)^15 · maxFinite` exceeds the threshold, clauses 6–8 fail, and v2.2 still accepts `−∞`.

   Rechecked the original S13 input separately. It passes the new test as intended. Describe the proved sufficient condition accurately and explicitly leave any stronger requirement to the owner.

3. **Variant scope.** `R:236,504` says every variant. `T/Proofs/ContractV2_2.lean:185–194,228–251` requires `IsNeonFamily`. General `o` applies to nonempty calls. The model contract itself fixes `o = +0`. `Schedule.lean:111–114` also defines non-NEON variants.

### Should-fix — AGENT-FIXABLE

- **First-return option incomplete.** `R:257–270`. The vendor lemma requires non-executable LR, executable-image coverage, image well-formedness and preservation conditions. See `Equivalence/Proofs/NoSvcTrace.lean:2149–2165`. LR outside the function alone does not suffice without confinement or equivalent reasoning. An actual `ret` is a transition property, not expressible merely by the existing final-state post.
- **Undecodable fallback.** `tools/checks/aarch64_words.py:128–136`. With mocked disassembler output, `deadbeef .word 0xdeadbeef` and a matching word with no mnemonic both classify as clean. Reject missing decodes and data directives explicitly. Current GNU fixtures and the direct trap masks work.
- **Lint escapes.** `ci/lint_axioms.py:7,25–29`. Lean accepted `axiom«x y» : False` and a multiline axiom following `def s := r#"""#`. The lint accepted both. Independently confirmed the authoritative audit rejects the former. Extend lexical handling.
- **STATUS requirement.** `ci/pinned_files.txt:1–10` explicitly lists five unheaded files. Hashing protects their meaning, but brief item 3 requested headers too. Add them or move the relevant definitions.
- **Marker provenance.** `.github/workflows/ci.yml:96–98`. CI trusts the marker branch-name suffix without checking its target or provenance. Existing markers are genuine. Validate target equality and document or enforce who can create these refs.

### Notes — AGENT-FIXABLE

- `C:406–409` newly claims v2.2 is unwired. Contradicted by `lean/FPLean.lean:42,45`, `ci/audit_required.txt:65–79`, `ci/statements.sha256:13`.
- `T/Proofs/SpecialV2_1.lean:11–12`, `C:307–308` still describe every root path meeting zero. The corrected definition comment at `:167–168` is accurate.
- `reports/phase0/novelty.md:239,248–258` retains present-tense flagship verification language. The cited [upstream ray-tracer passage](https://github.com/anthropics/rattle/blob/3237c14/rattle/examples/ray_tracer/README.md#L208-L210) conditions termination on the caller holding no locks. Ordinary-scene restrictions concern convergence separately.
- `R:278,287` should reference `contract_v2.md` §5. `R:499,501` swaps R3-2 and R3-3.
- T-11 genuinely originated in round 2 (`1f9676e`). The current historical attribution is correct.

## AGENT-FIXABLE list

1. **Blocking:** B13–B15. Fix fail-open dependencies, wheel controls and incorrect contract descriptions.
2. **Should-fix:** first-return option prerequisites, decoder fallback, lint, headers and marker provenance.
3. **Notes:** stale documentation above.
4. **Phase 2, already disclosed:** concrete flagship bytes and witness, whole-kernel flags evidence, loop invariants and binary T1. No CP1 blocker from these.

## OWNER DECISIONS — review of §7

The structure is substantially complete. No new major decision category is needed. Separate the stronger infinity requirement from approval of the proved sufficient condition. Gate implementation defects remain agent work.

| § | Recommendation |
|---|---|
| 1. Model contract | Approve v2.2 with its **actual sufficient condition**. Explicitly decide whether stronger coverage is required later. |
| 2. Accuracy | Freeze `refDepthD`. The disproved shared depth-3 option is correctly withdrawn. |
| 3. Judgment | Accept eventual outcome for CP1 evidence. Target first-return for Phase 2 with explicit LR and preservation/confinement conditions. Decide actual `ret` separately. |
| 4. Binary statements | Hold approval. General `o`, `4 ≤ n < 2^61`, separate short-input work. Keep the 48-bit bound derived. |
| 5. FPSR | Exact versioned T1, contract mask **`0x15`**. Defer stronger admissible-input IOC/OFC exclusion. |
| 6. Trusted rows | Confirm CP0 baseline. Approve T-3 narrowly, T-5 for spikes, T-7 as hypothesis, T-4/T-8 subject to §3. Hold T-11 until B14. Keep T-6, T-9, T-10 proposed. |
| 7. T1 route | Conditional segment-and-glue. |
| 8. Budget | Fund only the two proposed spikes, then re-estimate. |
| 9. Scope | Approve pinned wheel, single-thread contiguous binary32, FPCR=0, enabled non-streaming SVE128 at VL128, separate DEFAULT. |
| 10. Skeleton | Approve v2 and conditional γ. Retain `SumT1Trusted`. |
| 11. Other statements | Approve bridge, generic T2, schedule, certificate and statement inputs. Classify both trusted-form spikes as evidence. |
| 12. Model binding | Approve policy after B13. Protect marker authority. |
| 13. Statement gate | Approve protected-ref comparison. Owner controls authority, agent implements comparator. |
| 14. Commit messages | Retain existing rule. No further decision needed. |

**Verification limits:** No full Lake build or file modifications. Lean reproductions used stdin. Local trap diagnosis used mocked disassembler output alongside real CI fixture logs. Wheel verification used archived ARM evidence and independently recomputed listing digests. The wheel was not downloaded locally.
