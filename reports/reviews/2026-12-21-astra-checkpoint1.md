**Verdict — HOLD Checkpoint 1 approval.** The core mathematics looks sound. I found no unapproved axiom in the reported proofs, but the audit has escape routes, the hardware evidence contains demonstrably incorrect claims, and the proposed contract can silently weaken across versions.

Paths below use `F/` for `lean/FPLean/`, `T/` for `F/Kernels/TorchSum/`, and `V/` for `vendor/code-verification/arm64-semantics/`.

## Blockers

### B1. The published conformance numbers are wrong

The reports claim 263 source-order mismatches. The underlying model report says 123,701. Both cannot be correct given zero wheel-order mismatches. (`reports/phase0.md:204–216`, `reports/phase1.md:90–94`, `reports/phase0/hw/conformance/RESULT.md:10–14`, `reports/phase0/l1_model.md:202–203`)

I independently regenerated the complete seeded corpus and replayed both operand orders against the [archived hardware output](https://github.com/Simonexc/floating-point-lean/blob/ci-results/run-50699988780-1/torch_sum/torch_sum_auto.txt.gz). Both input and hardware SHA-256 digests matched the committed records.

| Comparison | Mismatches |
|---|---:|
| Wheel order | **0** |
| Source order | **123,701** |
| Including NaN sign changes | 70,038 |
| Differences involving a non-NaN | 0 |

Evidence: `reports/phase0/hw/conformance/{cases.sha256,torch_sum_auto.txt.gz.sha256}:1`, `tests/conformance/gen_sum_cases.py:240–251`, `T/Schedule.lean:103–109,229–249`.

The comparator calls *any* pair of NaNs a payload-only difference, including sign changes. Worse, I reproduced a successful exit after deleting the final hardware result from a two-case comparison. `zip` consumes the corresponding case and model lines before discovering EOF. (`tests/conformance/compare_sum.py:37–58`)

**Fix:** correct the reports, use `zip_longest`, classify sign and quiet-bit differences separately, and archive model-output digests alongside hardware digests.

### B2. The advertised regression gate can pass after a mismatch

The brief explicitly makes mismatches blocking. The operating plan requires conformance and statement comparison on every push. (`tasks/PHASE0_1.md:199–204`, `OPERATING_PLAN.md:69–71,143–144`)

- Both extended cosim exit codes are swallowed by subsequent `echo` commands. The workflow additionally marks the experiment step `continue-on-error`. (`ci/arm_experiments.sh:6–13`, `.github/workflows/ci.yml:69–75`)
- Extended cosim compares hardware against committed digests. CI regenerates expectations only for the small scalar corpus. A changed Lean extension can therefore pass against stale expectations. (`ci/arm/fp_cosim.sh:42–50`, `ci/arm/prog_cosim.sh:39–46`, `.github/workflows/ci.yml:41–44`)
- Torch conformance compares two torch runs, logs disagreement without failing, and performs no Lean comparison. (`ci/arm/torch_sum_conformance.sh:40–51`)
- The workflow builds, audits and lints without enforcing the proposed statement comparator. (`.github/workflows/ci.yml:25–45`)

**Fix:** propagate failures, bind digests to the current model, and enforce the approved-statement comparison before accepting repairs.

### B3. T-4 misstates the trusted execution semantics

`TRUSTED.md:12` explicitly says `Program.pureMem` means no syscalls. The vendor defines it using **the full modeled Linux syscall table**. `Program.noSyscalls` is a separate definition. `StepExt` delegates ordinary instructions, including `SVC`, to that semantics. (`V/Arm64/Trusted/Process/Semantics.lean:45–46,61–64`, `V/Arm64/Trusted/ISA/Semantics.lean:111–117`, `F/Trusted/ISAExt.lean:146–154`)

There are two further specification consequences.

- “Touches only the resources in `visPre`” overstates a final-state separation-logic assertion. It does not constrain intermediate accesses. (`T/Spec.lean:232–247,274–281`, `V/Specs/Dsl/Core.lean:185–191`)
- `Returned` tests PC, SP and running status. Entry permits LR equal to entry PC, and reachability permits immediate success. This cannot establish execution through an actual return instruction or first-return behavior for every individual invocation. (`V/Specs/Dsl/Core.lean:142–152`, `F/Trusted/ISAExt.lean:163–171`)

There is no indication that the existing kernels actually invoke syscalls. The issue is the strength and description of the trusted judgment.

**Fix:** correct T-4, explicitly document the unlimited-resource and address-space hypotheses, and prove execution confinement or narrow the footprint claims. (`V/Specs/Dsl/Linux.lean:39–54`)

### B4. The frozen accuracy contract depends on mutable schedule code

`depthD`, `depthBound` and therefore `Admissible` depend directly on `levelPower`, defined in the versioned schedule. (`T/Spec.lean:72–94,104–110`, `T/Schedule.lean:125–132`)

A schedule revision can consequently increase the permitted error **and simultaneously exclude more inputs**, without changing the text of the supposedly frozen accuracy statement. `ModelContract` also embeds structural properties of the current schedule. (`T/Spec.lean:118–141,157–159`)

This defeats the separation required by `OPERATING_PLAN.md:67–71`.

**Fix:** put the reference budget and its entire dependency closure in the frozen specification. Require each candidate schedule to certify compliance against that fixed function.

## Should-fix

### S1. The axiom audit misses genuine top-level theorems

The exact-commit [CI build log](https://github.com/Simonexc/floating-point-lean/actions/runs/50707212806/job/156469337763) confirms 510 checked declarations and zero violations, at log lines 133, 1827 and 1912. I also checked that the current import closure reaches all 64 Lean source files under `FPLean`.

The audit goes beyond the manually pinned theorems. Nevertheless, it filters out `name.isInternalDetail`, checks only imported declarations and accepts any positive theorem count. (`ci/AxiomAuditBuild.lean:1–4,31–44`, `F/Spikes/AxiomCheck.lean:19–34`, `F/Skeleton/AxiomCheck.lean:10–35`)

I reproduced on the pinned Lean toolchain that both a private theorem and a **public theorem named `proof_42`** satisfy that exclusion predicate. Either can depend on an unauthorized axiom and escape direct checking. Dependencies of checked theorems remain transitively audited. The source lint also omits `axiom`. (`ci/lint.sh:5–8`)

That contradicts `PLAN.md:26` and `reports/phase1.md:13–16`.

**Fix:** remove the name exclusion, reject unauthorized axiom declarations, check module completeness, and add deliberately failing audit fixtures.

### S2. “For all n” hides provably empty domains

- The walking skeleton requires `(n−1)·2⁻²⁴ < 1`. Its real-number specification has **no admissible input at any n ≥ 16,777,217**, including all-zero arrays. (`reports/phase1.md:27`, `F/Skeleton/SpecTrusted.lean:89–91`, `F/Skeleton/SpecReal.lean:27–30`, `F/Lemmas/SumTree.lean:98–102`)
- Generic T2 requires finite leaves and no overflow. The γ inequality additionally requires `h·u < 1`. The report's unrestricted chained inequality omits these conditions. (`reports/phase1.md:26`, `F/Lemmas/SpecSumTree.lean:27–47`)
- The flagship's nominal `n < 2⁶¹` cannot describe realizable inputs at `n ≥ 2⁴⁶` under the 48-bit mapped-address invariant and disjoint output requirement. Similarly, `VisT1 code` is trivially true for `code.length > 2⁴⁸`. (`T/Spec.lean:221–230,270–281`, `V/Specs/Dsl/Linux.lean:39–54`, `V/Specs/Dsl/SepLogic.lean:215–227`)

The actual witnesses are meaningful. The skeleton exhibits a 15-step run, albeit returning to an unfetchable sentinel. The model witnesses exhibit nonzero error at n=4 and 554, with the latter exceeding the depth-26 budget. (`F/Skeleton/AdequacyWitness.lean:40–67`, `T/Proofs/Witness.lean:93–120`)

Use the already proved power-form fold bound as the primary skeleton guarantee and γ as a conditional corollary. (`F/Lemmas/SpecSumTree.lean:59–67`)

### S3. The binary contract drops safety precisely on exceptional inputs

`VisContract` places admissibility outside the entire subroutine judgment. Thus no termination, frame, ABI or fault guarantee applies to NaNs, infinities, or even `[maxFinite, +0, +0, +0]`, whose exact sum is representable but fails the sufficient overflow test. (`T/Spec.lean:104–110,258–262,278–281`)

Further weaknesses:

- Empty input specifies `+0`. Nonempty signed-zero inputs could return `−0` under the frozen accuracy and special-value clauses, despite the schedule's final addition of `+0`. (`T/Spec.lean:147–154`, `T/Schedule.lean:244–253`, `F/Bridge/SpecFAdd32.lean:152–155`)
- `[+∞,0,0,0]` could return `−∞`, and a NaN input could return a signaling NaN. Both satisfy `TorchSum_Special`. (`T/Spec.lean:149–154`)
- `∃ f : BitVec 32, fpsr' = fpsr ||| f` permits setting every FPSR bit, including unrelated cumulative status bits. (`T/Spec.lean:256–262`, `reports/phase1/contract.md:82–86`)

Require unconditional machine safety for valid calls, conditional numerical accuracy, `+0` for all signed-zero inputs, quiet NaNs, and correct infinity signs where finite-subtree overflow cannot interfere. Restrict FPSR changes to justified exception bits. Keep exact NaN selection and exception accumulation in versioned T1.

### S4. The hardware provenance is mixed, and coverage is overstated

The archived runner metadata contradicts the blanket N2 attribution in `reports/phase1.md:47–58` and `reports/phase0/hw/conformance/RESULT.md:3`.

| Archived run | Actual CPU |
|---|---|
| [Main torch conformance, hardware.txt:7](https://github.com/Simonexc/floating-point-lean/blob/ci-results/run-50699988780-1/hardware.txt#L7) | Neoverse-V3 |
| [FP cosim, hardware.txt:7](https://github.com/Simonexc/floating-point-lean/blob/ci-results/run-50702303017-1/hardware.txt#L7) | Neoverse-N2 |
| [Program cosim, hardware.txt:7](https://github.com/Simonexc/floating-point-lean/blob/ci-results/run-50705352114-1/hardware.txt#L7) | Neoverse-V3 |
| [lp5 conformance, hardware.txt:7](https://github.com/Simonexc/floating-point-lean/blob/ci-results/run-50704564773-1/hardware.txt#L7) | Neoverse-N2 |
| [Latest cosim rerun, hardware.txt:7](https://github.com/Simonexc/floating-point-lean/blob/ci-results/run-50707212806-1/hardware.txt#L7) | Neoverse-N2 |

The later N2 run materially strengthens the evidence. I matched all 400 FP and 201 program chunk records against the committed digests. (`tests/fp_cosim/digests.txt:1–402`, `tests/fp_cosim/prog_digests.txt:1–203`, `tests/fp_cosim/params.sh:3–6`)

Other corrections:

- 1,022,500 of 1,045,293 conformance cases come from lengths ≤200. The lp5 corpus contains **326,031,569** elements, maximum n=33,556,907. The reported 460 million and upper endpoint are wrong. (`tests/conformance/gen_sum_cases.py:224–231,240–251`, `reports/phase1/hw/conformance_lp5/RESULT.md:5–7`)
- Directed FADDA pair placement does not guarantee that the intended lane is active or that the accumulator is still the specified operand. (`tests/fp_cosim/gen.c:53–62,144–150`, `reports/phase1.md:60–62`)
- Hardware initializes FPSR to zero, leaving preservation of existing sticky bits experimentally unchecked. VL128 also cannot exercise clearing Z bits above 128. (`tests/fp_cosim/hw.c:21–24,37–40`)
- The “exact tail” corpus supplies x5 and x6 externally, omitting their actual calculation. Only a subset ends at the guard page. (`tests/fp_cosim/progs.txt:31–35`, `tests/fp_cosim/pgen.c:113–125`, `kernels/torch_sum/wheel/vis_float_SVE128.s:251–260`)

### S5. Phase 2's principal obstacle is loss of SVE state at proof boundaries

The vendor proves `MachineRegs.ofState (s.setSve sve) = MachineRegs.ofState s` for **arbitrary SVE replacement**. The ground adequacy postcondition exposes `MachineRegs`; the spike's heap congruence also permits changing SVE state. (`V/ProofLib/BV/Regs.lean:504–505`, `V/ProofLib/Logic/Core.lean:7132–7154`, `F/Spikes/VSum/Glue.lean:54–73`)

Consequently the existing segment interface cannot carry VL or P0 to the next segment. The flagship requires both across `whilelo`, `ld1w` and `fadda`. (`F/Spikes/VSum/Proof.lean:79–104`, `kernels/torch_sum/wheel/vis_float_SVE128.s:254–260`)

This invalidates the assumption that FADDA merely adds one mechanical boundary. **The 2–4 agent-day estimate is not credible as a delivery commitment.** (`reports/phase1/vsum_spike.md:163–183`)

First prove VL preservation through the prefix, then execute the complete predicated tail as a full-state `StepReachesExt` block and demonstrate re-entry into ProofLib. The actual scalar remainder is at most seven elements, hence at most two VL128 iterations. (`T/Schedule.lean:229–242`)

## Notes

### N1. The core theorem inventory checks out, with narrower meanings

The scalar bridge really proves exact subnormal-range addition using the integer multiple of `2⁻¹⁴⁹` representation. The zero-extra-term claim is justified under the stated finite/no-overflow assumptions. The advertised `x + ±0 = x` requires finite nonzero `x`. (`F/Bridge/Proofs/FAdd32.lean:116–141,153–167`, `F/Bridge/SpecFAdd32.lean:152–155`, `reports/phase0.md:136–142`)

The scalar and vector spikes, trusted skeleton, generic tree results, and wheel model contract have corresponding theorems. (`F/Spikes/{Add,Sum,SumUnroll2,SumN2,VSum}/Proof.lean:12,65,179,251,230` respectively, `F/Skeleton/Adequacy.lean:122–138`, `F/Lemmas/SumTreeProofs.lean:207–221,284–294,395–406`, `T/Proofs/Contract.lean:82–90`)

All six mutation kills exist. The claim that m3, M5 and M6 satisfy the real contract goes beyond the proofs. M5 has universal numerical accuracy, M6 has accuracy on its counterexample, and m3 has a T1 refutation. The full skeleton post also requires exact flags. (`reports/phase1.md:94`, `F/Mutation/Trusted.lean:96–125,168–180`, `F/Mutation/Model.lean:67–91`, `F/Skeleton/SpecTrusted.lean:73–77`)

### N2. T-3 is technically defensible within its stated FP environment

I found no discrepancy in operand ordering, active-element selection, NaN priority, cumulative FPSR updates or destination zeroing against the [FADD ASL](https://www.scs.stanford.edu/~zyedidia/arm64/fadd_advsimd.html) and [FADDA ASL](https://www.scs.stanford.edu/~zyedidia/arm64/fadda_v_p_z.html). (`F/Trusted/ISAExt.lean:53–58,82–103,117–123`, `V/Arm64/Trusted/ISA/Float.lean:74–83,231–248`, `V/Arm64/Trusted/ISA/State.lean:170–177,232–234,299–301`)

The two conservativity theorems establish exactly T-3's narrow claims. They establish equality off claimed words and exclude running base successors on claimed words. Full base-trace inclusion would be false because unsupported-instruction halts are replaced. (`TRUSTED.md:11`, `F/Trusted/Proofs/ISAExt.lean:35–48`, `F/Trusted/Proofs/ISAExtDecode.lean:120–146`, `F/Spikes/VSum/Glue.lean:30–52`)

### N3. Several depth descriptions are mathematically reversed or inaccurate

Astra's bound imposes a **stronger** admissibility hypothesis. The repository itself proves the implication in that direction. Its slack at n=4 is 51. Also, D(2³¹)=461, whereas 463 is the running maximum attained earlier. (`T/Spec.lean:69–94,137–141`, `T/Proofs/Witness.lean:87–91`, `T/Proofs/Depth.lean:315–326`, `reports/phase0.md:220`, `reports/phase0/l1_model.md:142`, `reports/phase1.md:95–99`)

## Recommendations on the five owner decisions

| Decision | Recommendation |
|---|---|
| **1. Contract** | **Amend before freezing.** Keep n≥4 for the inner binary. Separate unconditional safety from conditional accuracy, strengthen exceptional-value behavior, and constrain FPSR changes. Keep payload selection versioned. (`T/Spec.lean:147–159,252–281`) |
| **2. Trusted rows** | **Approve T-3, T-5 for spikes, and T-7 as an explicit hypothesis. Correct T-4. Withhold T-6 and T-8.** T-6 additionally omits the BF16 capability requirement and incorrectly sends n=0 through `row_sum`. (`TRUSTED.md:11–16`, `reports/phase0/wheel_recon.md:218–226`, `reports/phase0/l1_model.md:25–29`) |
| **3. T1 route** | **Choose (a), conditionally.** Require the full-state SVE preservation and re-entry demonstration before budgeting the flagship. A decoder patch alone leaves the register projection problem intact. (`V/ProofLib/BV/Regs.lean:504–505`, `F/Spikes/VSum/Proof.lean:79–104`) |
| **4. Scope** | **Approve a narrowly pinned scope.** Single thread, contiguous 1-D binary32, pinned wheel and capability, FPCR=0, VL128 for SVE. Give DEFAULT its own binary judgment without an unnecessary VL requirement. Treat n=0 and n=1–3 separately. (`reports/phase1/contract.md:9–19`, `T/Spec.lean:264–281`) |
| **5. Accuracy budget** | **Freeze an independent reference `depthD`.** Use `depthNZ` internally to establish stronger certificates and accommodate alternative schedules. Keep the power form primary and γ conditional. (`T/Spec.lean:91–141`, `F/Lemmas/SpecSumTree.lean:27–47`) |

**Review limitations:** I inspected source and exact-commit CI evidence. I independently replayed the seeded conformance corpus using a separate binary32 evaluator with explicit Arm NaN handling. I did not perform a fresh local Lean rebuild or a new physical ARM run. No repository files were modified.
