# ANOTHER FIX ROUND NEEDED

The new Lean results hold up under review. **Five blocking findings remain**, principally in CI and trust accounting. No existing theorem appears weakened. Hold Checkpoint 1 approval.

Reviewed `e4bd0d0..78a1f30`. Paths below abbreviate `F = lean/FPLean`, `T = F/Kernels/TorchSum`, `S = F/Spikes/SveTail`, `R = reports/phase1.md`.

## Resolution table

| Round-2 finding | Verdict | Evidence / residual |
|---|---|---|
| B5 | **RESOLVED** | Reproduced both GNU awk escapes. Both now exit 1, identical control exits 0. `ci/compare_exact.sh:10–24`, `ci/gate_fixtures/run.sh:14–21`. |
| B6 / F-1 | **PARTIAL** | `TRUSTED.md:12`, `F/Trusted/Judgment.lean:25–40` corrected. False first-return claim survives elsewhere. B8 below. |
| B7 / N-3 | **PARTIAL** | Missing/failing disassembler, `.inst` and `udf` handled. Other undecoded representations still pass. B9. |
| S6 | **PARTIAL** | Certificate moved unchanged. 56 theorem types hashed. Definitions determining some headline meanings remain unhashed. B11. |
| S7 / N-7 | **RESOLVED** | Reproduced rejection of `sorryAx` in a `def`, an opaque and an instance via Lean stdin. `ci/AxiomAuditLib.lean:53–76`. |
| S8 | **PARTIAL** | Offline separation, mandatory capabilities, weekly/manual/full jobs implemented. Dependency detection fails open. B10. |
| S9 | **PARTIAL** | Signed zeros and UFC closed. Infinity condition weaker than brief item 4. S13. |
| S10 | **RESOLVED** | Independently reproduced `0x3f800004`, error `3.999999523u` versus `3.000000894u`. Lean theorem at `T/Proofs/BudgetCounterexample.lean:35,55–93`. Invalid option survives in §7. |
| S11 | **PARTIAL** | T-6d, T-10 corrected. T-11 added, library and word hashes checked. Wheel coverage and evidence defects remain. |
| S12 | **RESOLVED** | Restricted preservation and concrete composition proved. `S/PrefixP.lean:112–140,165–198`, `S/Chain.lean:240–255,270–280,327–375`. |
| S4 / F-3 | **RESOLVED** | Historical CPU attributions corrected. `reports/phase0.md:3–5,209–210`, `LOG.md:117–123,171`, `F/Trusted/README.md:62–63`. |
| N1 / N3 | **RESOLVED** | `reports/phase0.md:142–143`, `T/Spec.lean:137–142`. |
| N4 | **PARTIAL** | Count, ulp and inactive predicates corrected in `R:83–98`. Contradictory coverage claims survive. B12. |
| N5 | **RESOLVED** | `R:20–22,352–355` distinguishes binary statements and four-of-six implication. Certificate supplies the other two. |
| N6 / F-2 | **PARTIAL** | Withdrawn estimate and most stale instructions fixed. Several new stale instructions remain. S14. |
| F-4 / F-5 | **RESOLVED** | `T/CertificateV2.lean:22–24`, `ci/audit_required.txt:28–38`. All seven requested names present. |
| N-1 | **RESOLVED** | Lint scope extended as requested. `ci/lint.sh:8–17`. |
| N-2 | **PARTIAL** | Atoms hashed. `ci/check_statements.sh:15–16` exempts all `Proofs/` paths from the requested header rule. |
| N-4 | **NOT RESOLVED** | Whole-kernel FPSR evidence remains Phase 2 work, explicitly disclosed. |
| N-5 | **NOT RESOLVED** | No binary precondition witness or concrete flagship `code` instantiation. Phase 2 work. |
| N-6 | **RESOLVED** | All three requested v2 kills and both v2.1 distinguishing examples. `T/Proofs/MutantsV2.lean:43–66,82–99,154–159`. |
| N-8 | **RESOLVED** | All five new commit messages comply. |
| N-9 | **RESOLVED** | Accepted design. Unconditional skeleton T1 remains separate. `F/Skeleton/SpecTrusted.lean:83–85`. |
| N-10 | **RESOLVED** | Sample step took approximately 12½ minutes on HEAD, down from 46. |

| Fix brief | Verdict | Residual |
|---|---|---|
| 1. Gates and planted run | **PARTIAL** | B9–B11. All recorded plants did fail and the revert restores the exact original tree. |
| 2. Trust and SVE | **PARTIAL** | B8, B9, B12. SVE work complete within the requested scope. |
| 3. Evidence and reports | **PARTIAL** | B8, B12, S14. |
| 4. v2.1 draft | **PARTIAL** | Mixed-sign infinity case omitted. |
| 5. Rattle and evidence table | **PARTIAL** | B12, S15. |
| 6. Owner decisions | **PARTIAL** | Missing choices and invalid option, detailed below. |
| 7. Close | **RESOLVED** | Green HEAD run, costs logged, no Phase 2 work or independent review by the fixing session. |

### CI verification

| Commit | Run | Independently checked |
|---|---|---|
| `78a1f30` | [50830272336](https://github.com/Simonexc/floating-point-lean/actions/runs/50830272336) | Green, N2. 2,287 theorems + 861 other declarations, zero violations, 56 types, 34 statement files. Full job skipped as expected. |
| `21e161a` | [50809788925](https://github.com/Simonexc/floating-point-lean/actions/runs/50809788925) | Green, V3. Checked all 12 shard logs, 1,800 distinct chunks with correct shard assignment, all 1,045,293 torch cases. |
| `5117548` | [50809777974](https://github.com/Simonexc/floating-point-lean/actions/runs/50809777974) | Red, V3. Confirmed planted failures in Lean and ARM logs. All 12 shards detect the changed committed torch output. |

Independently matched the archived scalar outputs, 1,800 chunk digests and both decompressed torch streams against the corrected expectations on **all three runs**. The plant changed expectations and dispatch, as documented.

The additional HEAD [run 50837011566](https://github.com/Simonexc/floating-point-lean/actions/runs/50837011566) was still running when checked.

## New findings

### Blockers — AGENT-FIXABLE

**B8 — First-return claim still false.**

`R:54,336` and `T/Spec.lean:264–267` explicitly retain “first returned state”. `F/Trusted/ISAExt.lean:165–172` has neither a first-return guard nor a positive-step requirement. Correct every occurrence. Keep the semantic choice separate.

**B9 — Trap and wheel gates still accept incomplete evidence.**

- Reproduced acceptance of `d4000001 .word 0xd4000001` and `d4000001 nop` alongside a valid instruction. Both encode `svc #0`. `tools/checks/no_trap_insns.sh:20–33,45` trusts mnemonic text, ignores unrecognised lines and uses `objdump -d` without zero-block coverage.
- `tools/checks/wheel_bytes.py:47–60,77–89` iterates existing listings without requiring the recorded set. An in-memory test with a matching mock ELF digest and no listings returned **PASS**. Deleting a callback listing escapes this check.
- The informational probe installs unpinned torch first. The mandatory install does not force replacement of an existing same-version distribution. The installed library hash remains effective, but provenance of the complete installed wheel is weaker than claimed. `.github/workflows/ci.yml:143–151`, `ci/arm/torch_sum_conformance.sh:31–39`. [pip installation options](https://pip.pypa.io/en/stable/cli/pip_install/)

Require complete manifest coverage, executable-byte decoding with complete address coverage, and a single pinned installation.

Current artifacts pass independent inspection. All five listing hashes and contiguous ranges match, and all 68 chain bytes match the listing.

**B10 — Full-regeneration decision fails open.**

`ci/model_deps_changed.sh:6,11–19` ignores failures of dependency discovery and `git diff`. Injecting a diff failure with exit 128 produced **`false`, exit 0**. The workflow consequently skips full regeneration.

`ci/model_hash.py:24,36–46` also misses valid multiline imports. Lean accepted `import` followed by `Lean` on the next line. The regex did not.

Additionally, `ci/check_model_binding.sh:52–68,82` launches fresh Bash workers without inherited `errexit` or `pipefail`. A model producing matching output and subsequently exiting nonzero can pass. Reproduced this shell behaviour.

Fail closed, use Lean-derived dependencies or a conservative source superset, and enforce worker exit statuses. Compare against a successfully fully validated dependency state, since an intervening failed push followed by a documentation-only push otherwise bypasses full validation.

**B11 — Headline type hashes do not protect all headline meanings.**

`ci/AxiomAuditLib.lean:83–89` hashes printed types containing constant names. `ci/check_required_types.sh:4–6` assumes those definitions are pinned. That assumption is false.

Examples include `NoUFC` in `T/Proofs/SpecialV2_1.lean:26,118`, `RestrictedAt` and `SveP` in `S/PrefixP.lean:87–94`, and the mutant inputs in `T/Proofs/MutantsV2.lean:40,50,71`.

In Lean stdin, replacing a `NoUFC` predicate body with `True` produced identical `pp.all` theorem-type output. The current proofs are genuine. The gate cannot establish the advertised protection against future weakening.

Pin the semantic definitions used by headline statements, including witness inputs.

**B12 — TRUSTED evidence table contains demonstrably false claims.**

| Claim | Contradictory evidence |
|---|---|
| Every directed FADDA pair performs the first addition | `TRUSTED.md:11`, `tests/fp_cosim/README.md:26–29` versus `gen.c:54–61,145–149`. 5,000 cases perform none. |
| FPSR starts at zero in every hardware case | `TRUSTED.md:32`, `R:88–89`. `tests/conformance/run_torch_sum.py:33–51` neither resets nor reads FPSR. |
| Forced SVE requests, multithreading and flush-denormal mode never tested | `TRUSTED.md:50–54` versus `reports/phase0/hw/dispatch_probe_run50697810823.json:20–34,213–218,447–450,663–666`. All three were probed. |
| Only one FADDA encoding executed | `TRUSTED.md:47` versus `tests/fp_cosim/hw.c:7` and `tests/fp_cosim/progs.txt:33–35`. The tail uses a second encoding. |

Separate instruction cosim, dispatch probes and whole-kernel conformance evidence.

### Should-fix — AGENT-FIXABLE

**S13 — v2.1 falls short of the requested infinity policy.**

Take `o = +0`, `x = [+∞, maxFinite, −1, +0]`. Opposite-sign overflow is impossible. Clause 6 fails its magnitude test, clause 7 fails on `−1`, and clause 8 does not apply. The post still accepts `−∞`.

`T/SpecV2_1.lean:35–39,64–78` openly defers the stronger property. `tasks/CP1_FIXES_R2.md:81` requested it. Draft the stronger version beside the existing proposal and prove it, or identify the precise unresolved proof obligation in §7.

The zero and UFC proofs look sound. `T/Proofs/SpecialV2_1.lean:115–164,182–227`, `T/Proofs/ContractV2_1.lean:48–79,135–175`.

**S14 — Stale reports survive the cleanup.**

- `reports/phase1/contract_v2.md:54,271–272` contradicts `T/CertificateV2.lean:22–24` and `lean/FPLean.lean:40–44`.
- `reports/phase1/sve_spike.md:393–395` says `Chain.lean` remains unhashed. It is recorded at `ci/statements.sha256:28`.
- `R:25–28,60,309–314` retains obsolete audit counts, an overbroad witness claim, and stale wheel and decision references.
- `T/Proofs/SpecialV2_1.lean:168–173` describes every root-to-leaf path meeting zero. The definition uses OR, meaning the tree contains **at least one** zero node. That suffices for the proof.

**S15 — Rattle comparison overstates bit-exactness and completion.**

Checked the requested upstream documents at `3237c14`. The target, verified backends, geometric-error proof, AVX kernels and hardware-testing comparison are substantially accurate. The production-binary/AArch64 distinction survives.

`reports/phase0/novelty.md:239–251` overstates two things:

- Rattle's rounding example does not guarantee bit-exact NaN payloads. Its [Nearest definition](https://github.com/anthropics/rattle/blob/3237c14/rattle/examples/rounding/specs/Lib.antt#L17-L19) uses `Gives`, whose [NaN case](https://github.com/anthropics/rattle/blob/3237c14/rattle/library/core/specs/Numbers/Elementary.antt#L43-L51) requires only a NaN.
- Our flagship binary verification is a **target**. Its T1 remains unproved. Qualify Rattle's termination claims too, given its [resource exclusions](https://github.com/anthropics/rattle/blob/3237c14/rattle/docs/THREAT_MODEL.md#L9-L17) and [ray-tracer conditions](https://github.com/anthropics/rattle/blob/3237c14/rattle/examples/ray_tracer/README.md#L208-L210).

No S1 stop-rule trigger.

### Notes — AGENT-FIXABLE

- `ci/lint.sh:15–17` misses valid multiline and Unicode-named axiom declarations. The authoritative project audit remains a backstop. Narrow the STATUS exemption to actual proof files instead of excluding every `Proofs/` path.
- `ci/audit_required.txt:39–58` pins generic v2.1 implications but omits their four specialised wrappers and `v2_allows_negZero_negO`. Add them for consistency.
- The SVE chain is a genuine composition. The suffix is one instruction, the prefix uses direct stepping, and the remainder is assumed. These limitations are accurately disclosed at `reports/phase1/sve_spike.md:383–392`. No additional CP1 proof requested.

## AGENT-FIXABLE list

1. **Blocking:** B8–B12. Correct trust claims, close the trap/wheel and regeneration escapes, and pin headline semantic dependencies.
2. **Before owner handoff:** S13–S15 and the §7 corrections below.
3. **Notes:** complete lint/header coverage and required theorem lists.
4. **Phase 2, already disclosed:** whole-kernel flags evidence, concrete flagship bytes, binary precondition witness, remaining loop and composition obligations. These do not independently block CP1.

## OWNER DECISIONS — review of §7

The 14-item structure is useful but incomplete. Remove the assertion at `R:213–214` that all fixable work is done.

| §7 | Recommendation |
|---|---|
| 1. Model contract | Prefer v2.1 over v2. Explicitly decide whether to require the stronger mixed-sign infinity guarantee. The all-zero condition includes `o` being a signed zero. FPSR belongs to the binary post. |
| 2. Accuracy | Freeze `refDepthD`. **Delete option (c)**. A disproved bound is not an owner choice. Any tighter budget needs a general-`o` certificate. |
| 3. Judgment | Accept eventual outcome for CP1 evidence. Decide first-return, execution confinement and actual `ret` separately before approving flagship claims. First-return also needs an LR-entry policy. |
| 4. Binary statements | Hold approval. Keep general `o`, `4 ≤ n < 2^61`, separate short-input work. `n ≤ 2^46` is a necessary bound, not an exact characterisation of realisable inputs. |
| 5. FPSR | Approve exact versioned T1 and contract mask `0x19`. Explicitly defer stronger admissible-input IOC/OFC exclusion. |
| 6. Trusted rows | Approve T-3 narrowly, T-5 for spikes, T-7 as hypothesis. T-4/T-8 subject to decision 3. Hold T-11 until B9. Keep T-6a–f, T-9, T-10 proposed. Explicitly confirm the deferred Checkpoint 0 ISA/IEEE baseline. |
| 7. T1 route | Conditional segment-and-glue. Vendor fork would require an explicit change to the vendoring rule. |
| 8. Budget | Fund only the two proposed spikes, then re-estimate. |
| 9. Scope | Approve pinned wheel, single-thread contiguous binary32, FPCR=0, enabled non-streaming SVE128 at VL128, separate DEFAULT. |
| 10. Skeleton | Approve power-form v2, conditional γ, and retain `SumT1Trusted` explicitly for unconditional safety. |
| 11. Other statements | Approve bridge, generic T2, versioned schedule and certificate. Explicitly classify trusted-form `VSumT1` and `SveTailBlock` as evidence or approved statements. Neither is covered by the ProofLib-only exclusion. |
| 12. Model binding | Approve the proposed policy after B10. Repairing implementation defects is agent work. |
| 13. Statement gate | Approve protected-ref comparison. Owner controls protection and approval authority. Comparator implementation is agent work. |
| 14. Commit messages | Retain the rule. Already mandated by the fix brief, so no additional decision is necessary. |

Two explicit questions from `reports/phase1/contract_v2.md:257–260,268–270` need consolidation into §7 — admissible-input flag exclusion and whether to state the 48-bit input bound directly. I recommend deferring the former and retaining the derived bound for the latter.

**Verification limits:** No full Lake build or repository edits. Local `OBJDUMP=false` returned failure, but the read-only sandbox also prevented `mktemp`; approval for an unrestricted rerun failed. The green HEAD fixture log independently confirms that exact negative test. Library-byte equality was verified through CI evidence and independently recomputed listing digests. The wheel itself was not downloaded locally.
