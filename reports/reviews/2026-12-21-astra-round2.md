# ANOTHER FIX ROUND NEEDED

The central Lean results hold up. **Three blockers remain** in the CI and trust-accounting work. I also found a concrete counterexample to the proposed tighter accuracy budget for general initial accumulators.

I checked `bec2c8e..e4bd0d0`, the [Lean CI log](https://github.com/Simonexc/floating-point-lean/actions/runs/50787890097/job/156730461872) (lines 1922–1940, 2038–2042), the [ARM CI log](https://github.com/Simonexc/floating-point-lean/actions/runs/50787890097/job/156730462485) (lines 117, 161, 187–230), and the planted run. I matched the scalar outputs and all 1,800 chunk records on each of runs 50772885339, 50773983031 and 50787890097. No full local Lake rebuild. No files modified.

Paths below abbreviate `F = lean/FPLean`, `T = F/Kernels/TorchSum`, `S = F/Spikes/SveTail`, `V = vendor/code-verification/arm64-semantics`, `R = reports/phase1.md`.

## Resolution table

| Round 1 | Verdict | Evidence and remaining gap |
|---|---|---|
| B1 | **RESOLVED** | Independently reproduced 123,701 differences and the source-order output SHA-256. Truncation now fails. `tests/conformance/compare_sum.py:38–46,61–96`, `tests/conformance/model_digests.txt:3–7`, `reports/phase0/hw/conformance/RESULT.md:12–20`. |
| B2 | **PARTIAL** | Extended gates propagate failures and default torch runs compare against Lean. Scalar comparison still accepts some mismatches. Statement comparison remains a self-recorded hash. `.github/workflows/ci.yml:50–63,75–91`, `ci/arm_experiments.sh:11–28`, `ci/check_statements.sh:6–20`. |
| B3 | **PARTIAL** | Syscalls, resource hypotheses and final-state footprint corrected. First-return claim remains false. Trap check fails open. `TRUSTED.md:12`, `F/Trusted/Judgment.lean:29–35`, `tools/checks/no_trap_insns.sh:8–17`. |
| B4 | **RESOLVED** | I checked the import closure. Independent reference functions and an actual schedule certificate exist. Certificate itself escapes the statement gate. `T/SpecV2.lean:1–5,54–85`, `T/Proofs/ContractV2.lean:35–57`. |
| S1 | **RESOLVED** | All 82 project modules reachable. No name exclusion, declaration check and negative fixtures present. Separate definition-audit gap below. `ci/AxiomAuditLib.lean:44–88`, `ci/audit_fixtures/run.sh:7–15`, `ci/lint.sh:6–12`. |
| S2 | **RESOLVED** | Power bound primary, γ conditional, v2 ⇒ v1 proved. Large witness establishes numerical admissibility only. Address-space limit formalised as ≤. `F/Skeleton/SpecTrustedV2.lean:36–64`, `F/Skeleton/ProofV2.lean:79–114`, `F/Skeleton/WitnessV2.lean:55–77`, `T/Proofs/RealisableV2.lean:74–102`, `R:36–38`. |
| S3 | **PARTIAL** | Safety has no admissibility antecedent. Quiet NaNs and torch signed zeros fixed. Infinity sign, general `o = −0` and UFC remain weaker than the requested behavior. `T/SpecV2.lean:145–163,214–222,279–307`. |
| S4 | **PARTIAL** | N2/V3 reruns and lp5 corrections confirmed. Historical CPU claims, short-case count and directed coverage still inaccurate. `R:68–96`, `reports/phase0.md:3–4,204–206`, `LOG.md:73–76,123`. |
| S5 | **PARTIAL** | VL, full-state tail and generic re-entry proved. Prefix P preservation and an instantiated chain remain open. `S/VlPreserve.lean:303–305,337–369`, `S/Block.lean:409–478`, `S/Reentry.lean:41–49,106–134`. |
| N1 | **PARTIAL** | Mutation wording corrected. Unqualified `x + ±0 = x` remains. `R:125–130`, `reports/phase0.md:138–142`, `F/Bridge/SpecFAdd32.lean:152–155`. |
| N2 | **RESOLVED** | Narrow conservativity claims supported. `F/Trusted/Proofs/ISAExt.lean:35–48`, `F/Trusted/Proofs/ISAExtDecode.lean:118–146`, `TRUSTED.md:11`. |
| N3 | **PARTIAL** | Independently confirmed D(2³¹) = 461, earlier maximum 463, slack 51 at n=4. The v1 docstring still reverses the hypothesis. `R:131–137`, `T/Spec.lean:137–141`, `T/SpecV2.lean:157–163`. |

### Fix brief

| Item | Verdict | Evidence |
|---|---|---|
| 1. Evidence | **PARTIAL** | B1 resolved, S4/N3 residuals above. lp5 count and range independently confirmed. `tests/conformance/gen_sum_cases.py:220–231`. |
| 2. Gates | **PARTIAL** | Three targeted ARM plants failed and were reverted. Scalar gate escaped testing. `reports/phase1/hw/cp1_fixes/plant_run50779743107.txt:1–4,29–31,38–59`. |
| 3. Audit | **RESOLVED** | All four requested changes implemented. `ci/AxiomAuditBuild.lean:18–20`, `ci/AxiomAuditLib.lean:48–88`, `.github/workflows/ci.yml:37–49`. |
| 4. TRUSTED | **PARTIAL** | T-6 split, BF16 and empty path corrected, T-8 unified. B3 remains. `TRUSTED.md:12–23`, `F/Trusted/Judgment.lean:46–54`, `F/Spikes/VSum/Spec.lean:87–89`. |
| 5. Contract/skeleton | **PARTIAL** | Model reproved, binary implications valid, differences table present. Special-value and FPSR gaps below. `T/Proofs/ContractV2.lean:266–334`, `T/Proofs/BinaryV2.lean:87–131`, `reports/phase1/contract_v2.md:123–142`. |
| 6. SVE spike | **PARTIAL** | Useful one-hour spike, documented obstacle and revised estimate. Prefix P proof missing. `LOG.md:33–35`, `reports/phase1/sve_spike.md:40–43,154–175`, `R:143–160`. |
| 7. Report/review/stop | **RESOLVED** | Report updated, Fable review saved, costs logged, Phase 2 deferred. `R:268–321`, `reports/reviews/2026-12-21-fable-cp1-fixes.md:1–13`, `LOG.md:6–11,29–56`. |

## New findings

### Blockers

**B5 — Scalar hardware gate accepts unequal bits. AGENT-FIXABLE.**

The `awk` comparison performs numeric conversion on hexadecimal strings resembling scientific notation. I changed expected result `042570e0` to `00042570` in an in-memory hardware stream. Both GNU awk and mawk reported zero mismatches. GNU awk also missed `61e55830 → 61e55831`.

Use exact byte comparison and validate record counts. The archived runs themselves match exactly.

`.github/workflows/ci.yml:75–82`, `tests/fp_cosim/expected_fadd32.txt:1010,1055`.

**B6 — First-return semantics are still misrepresented. AGENT-FIXABLE for prose, OWNER DECISION for semantics.**

`StepReachesExt.step` has no `¬ Returned` guard. It may continue past a returned state whose postcondition fails. `here` permits immediate success. Entry allows LR = entry PC. Consequently the judgment guarantees eventual satisfaction of the complete outcome on every path, without identifying the first return.

`TRUSTED.md:12`, `F/Trusted/Judgment.lean:32–35`, `F/Trusted/ISAExt.lean:164–171`, `V/Specs/Dsl/Core.lean:142–152,185–191`.

**B7 — The no-trap check fails open. AGENT-FIXABLE.**

`OBJDUMP=false tools/checks/no_trap_insns.sh` reported zero traps in every object and exited 0. `|| true` suppresses disassembler failure. The wheel check also scans textual listings, with no executable-byte validation or control-flow confinement proof. The callback contains calls outside the scanned region.

`tools/checks/no_trap_insns.sh:8–17`, `kernels/torch_sum/wheel/cascade_sum_float_loop_SVE128.raw.s:88,149,212`, `TRUSTED.md:12`, `tasks/CP1_FIXES.md:50–53`.

### Should-fix

**S6 — Statement gate misses the certificate and theorem types. AGENT-FIXABLE.**

`ScheduleCertifiesV2` is a `def` in an unhashed proof file. The required-name audit accepts any theorem of the same name, including one proving `True`. The binary implication theorems are absent from the required list. Updating the hash manifest requires no independent approval.

`T/Proofs/ContractV2.lean:46–57`, `ci/check_statements.sh:13–20`, `ci/audit_required.txt:18–26`, `ci/AxiomAuditLib.lean:73–80`, `OPERATING_PLAN.md:65–71`.

**S7 — Axiom audit accepts an unauthorised proof packaged as a definition. AGENT-FIXABLE.**

I ran the audit library through Lean stdin with `def bad : False := sorryAx False false` and an unrelated theorem. Lean printed `[sorryAx]` for `bad`, then the audit reported **1 theorem, 0 violations**. The lint regex misses `sorryAx`. This does not invalidate the current audited theorems.

`ci/AxiomAuditLib.lean:58–72`, `ci/lint.sh:6–12`, `PLAN.md:26`.

**S8 — Model binding is sampled and torch can skip comparison. AGENT-FIXABLE.**

A refreshed hash plus stale unsampled outputs can pass. `GEN_EXTRA` selects an offline-only path that returns success even after auto/default disagreement. The auto-capability assertion is conditional, permitting DEFAULT twice on an SVE CPU without BF16. The normal CI runs did use both capabilities.

`ci/check_model_binding.sh:11–13,38–59,70–74`, `ci/arm/torch_sum_conformance.sh:49–80`, `ci/model_hash.py:12–14`, `R:286`.

**S9 — Special-value and FPSR policy remains loose. OWNER DECISION.**

- `[+∞, maxFinite, 0, 0]` permits `−∞` because the sufficient finite-part test fails, although opposite-sign overflow is impossible.
- All signed zeros with initial `o = −0` permit `−0`.
- `0x1D` permits UFC. Binary32 addition under this FP environment has exact tiny sums. The flag theorem proves an upper mask, without establishing that UFC is reachable.

`T/SpecV2.lean:145–155,214–222`, `T/Proofs/SpecialV2.lean:52–87`, `F/Bridge/Proofs/FAdd32.lean:124–141`, `tests/fp_cosim/README.md:58–59`.

**S10 — Proposed tighter budget fails for general `o`. OWNER DECISION.**

At n=4 take `x = [1,b,b,b]`, `o=b`, `b=0x33800001`. I get `0x3f800004`, error ≈ `3.99999952u`, exceeding the proposed depth-3 allowance ≈ `3.00000089u`. The initial accumulator adds a genuine leaf. Current `refDepthD(4)=15` is safe.

`reports/phase1/contract_v2.md:228–235`, `T/Proofs/ContractV2.lean:75–80`, `T/Proofs/Witness.lean:38–39,47–53`, `T/Schedule.lean:59–67`.

**S11 — Trust evidence is incomplete. AGENT-FIXABLE for verification, OWNER DECISION for rows.**

The SVE spike pins disassembly text only. T-5 covers objects. The wheel-to-bytes assumption remains unaccounted for as a distinct trusted link. CI installs a version without enforcing the recorded wheel/library hashes. T-10 advertises skeleton witness cross-checks, while the binding script checks only two torch witnesses. T-6d should explicitly exclude n=0.

`S/Atoms.lean:12–17,29–46`, `TRUSTED.md:13–21`, `ci/arm/torch_sum_conformance.sh:25–28`, `ci/check_model_binding.sh:76–81`, `tools/wheel/extract.sh:16–32`.

**S12 — SVE prefix obligation remains achievable in narrower form. AGENT-FIXABLE.**

SVC havoc defeats arbitrary-segment P preservation. It does not defeat preservation for a prefix restricted to non-SVE, non-SVC instructions and vector FADD. The existing instruction lemma supplies much of that proof. Re-entry currently assumes a suitable `Reaches` suffix for every V3 value.

`S/VlPreserve.lean:23–27,303–305`, `V/Arm64/Trusted/ISA/Semantics.lean:64–67`, `S/Reentry.lean:106–134`.

### Notes

- **N4 — Evidence arithmetic. AGENT-FIXABLE.** The actual count with n ≤ 200 is **1,022,984**, including 484 fixed cases. Round 1 also missed these. Two of twelve FADDA patterns have no active lane, so 5,000 directed cases perform no addition. `0x73800000` is a full ulp at max finite. `tests/conformance/gen_sum_cases.py:240–251,280–289`, `tests/fp_cosim/gen.c:42–43,53–62,144–153`, `R:81–93`.
- **N5 — Overclaims persist. AGENT-FIXABLE.** The model implication supplies four of six conjuncts. The separate certificate supplies the rest. The report still says every listed statement is proved, despite explicitly unproved binary statements. `T/Spec.lean:156–159`, `T/Proofs/ContractV2.lean:318–334`, `R:20–25,229–234,303–306`.
- **N6 — Stale subreports. AGENT-FIXABLE.** Pending import and hash instructions are obsolete. The SVE report retains the withdrawn bounded estimate. `reports/phase1/contract_v2.md:252–262`, `reports/phase1/sve_spike.md:154–158,195–198`, `lean/FPLean.lean:32–39`, `ci/statements.sha256:20`.

## AGENT-FIXABLE

1. **B5–B7:** Replace scalar comparison, correct reachability descriptions, make trap scanning fail closed, and add negative fixtures.
2. **S6–S7:** Protect the exact certificate and headline theorem types. Audit definitions and opaques. Extend lint and fixtures.
3. **S8:** Separate offline experiments from mandatory CI, enforce both intended capabilities, and require complete regeneration when model dependencies change.
4. **S11–S12:** Verify wheel hashes, correct witness claims, and finish the restricted prefix-preservation lemma with a concrete composition test.
5. **N1, N3–N6, S4:** Reconcile all reports, historical log entries and coverage numbers. Preserve the existing proposed statement meanings.

## OWNER DECISIONS

| Decision | Recommendation |
|---|---|
| **1. Contract** | Retain unconditional safety, general `o`, n ≥ 4, and exact versioned T1. Strengthen infinity and zero clauses. Remove UFC after proving exclusion. Decide whether first-return semantics are required. Hold binary approval. `R:201–205`, `reports/phase1/contract_v2.md:236–251`. |
| **2. Trusted base** | Approve T-3 narrowly, T-5 for objects, T-7 as hypothesis. Hold T-4/T-8 pending B6–B7 and T-6/T-9/T-10 pending evidence corrections. Require an explicit wheel-byte link. `TRUSTED.md:11–23`. |
| **3. T1 route** | Prefer segment-and-glue conditionally. Require the two proposed de-risking spikes before committing a delivery budget. `R:143–160`. |
| **4. Scope** | Approve pinned single-thread contiguous binary32, FPCR=0, SVE128 with enabled non-streaming SVE and VL128, separate DEFAULT judgment. Keep short inputs outside the inner-binary claim. `T/SpecV2.lean:251–260,296–307`, `TRUSTED.md:11,14–22`. |
| **5. Accuracy budget** | Keep independent `refDepthD` and the power-form skeleton. Use `depthNZ` internally. Reject the suggested shared depth-3 alternative for general `o` pending a revised certificate. `T/SpecV2.lean:72–85`, `F/Skeleton/SpecTrustedV2.lean:53–64`, S10 above. |

**Hold Checkpoint 1 approval.** The remaining gate failures are reproducible, and several proposed semantic choices need explicit owner resolution.
