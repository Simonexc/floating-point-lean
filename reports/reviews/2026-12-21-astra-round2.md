## 1. Proof-driven development

**Yes, this changes the project's priorities substantially.** I would optimize for the cost of the *second* verification of a kernel. The first establishes feasibility. The second establishes whether proofs can become part of development. **High confidence.**

Keep binary-level verification as the final gate, with a reusable Lean model of the reduction algorithm as the developer-facing abstraction. I would use three layers:

- **Stable contract.** Mathematical function, accuracy budget, admissible inputs, memory safety and termination. Frozen before implementation.
- **Schedule model.** An executable description of chunking, accumulation order, vector lanes and tails, with generic accuracy theorems.
- **Binary refinement.** Prove the particular compiled artifact implements that schedule.

A compiler change preserving the schedule should require only binary proof repair. A reassociation may require a new schedule and a fresh application of generic accuracy lemmas. Changing the accuracy contract requires human approval.

This requires refining the semantic freeze in `OPERATING_PLAN.md`. Freeze the public contract and trusted foundations permanently across an experiment. Version the implementation-specific models and bytes separately, with explicit review of their changes. Otherwise legitimate development becomes impossible.

**The paper needs a longitudinal experiment.** I found an unusually good real-world candidate in [PyTorch commit 5ee61255](https://github.com/pytorch/pytorch/commit/5ee6125583eb6ac5c0bed805c34412c56614e57f), September 2026. It introduced precisely the NEON ILP and tail changes in your file to match AVX2/SVE256 FP32 computation.

Verify its parent, replay against the change, repair the proofs, then repeat with a compiler upgrade. Include a deliberately incorrect optimization and demonstrate a concrete counterexample.

Report unchanged theorem reuse, proof lines changed, unattended repair success rate, human interventions, elapsed CI time, tokens and cost. Include failed repairs. Compare agent repair against straightforward proof replay.

I would defer formal C++ or LLVM semantics. They introduce another substantial verification project. An untrusted LLVM/disassembly analyzer that proposes schedules and invariants for Lean to check would be worthwhile.

## 2. `torch.sum` as flagship

**Excellent choice for PDD and paper value. Moderate confidence in completing the actual wheel proof within five months.**

The historical commit gives you an additional, developer-motivated specification worth proving: equivalent FP32 accumulation order across different vector widths. You can establish this at the schedule level without verifying x86 machine code.

There is even a tiny regression example. Under round-to-nearest-even, consider

```
[16777216, 1, 0, 0, -16777216, 0, 0, 0]
```

The old four-lane NEON schedule produces **1**, the new schedule **0**. I checked the arithmetic with binary32 rounding, but have not run either PyTorch build. Both satisfy a reasonable forward-error contract. This illustrates why bitwise preservation across revisions would be the wrong universal development requirement.

### Scope and proof difficulties

Start with one contiguous FP32 row, contiguous reduced dimension, scalar output, one thread, default FPCR, non-SVE256 AArch64. Initially require \(n\ge4\).

Reading `SumKernel.cpp` reveals several important details:

- Lines 645–675 select four materially different paths after possible dimension swapping. The outer vector path accumulates independent outputs and has different tails. Exclude it initially.
- `acc_type<float,true>` really is float32, despite the CPU context. See [AccumulateType.h](https://github.com/pytorch/pytorch/blob/main/aten/src/ATen/AccumulateType.h).
- Lines 473–516 use eight four-lane accumulators. The cascade length is **\(m=\lfloor n/32\rfloor\)**. Remaining vectors are processed in pairs before merging accumulators. The scalar tail can contain **seven** elements. Eight partial lanes are then added sequentially.
- Lines 393–438 require an invariant describing a base-\(B\) counter, which inputs each accumulator represents, and its addition depth. Prove coverage and depth separately from FP arithmetic.
- Line 313 performs `*ptr += value`. Zero initialization at line 707 and the final addition belong in the specification, including signed-zero behavior.

Single-thread scope is honest. [TensorIteratorReduce.cpp](https://github.com/pytorch/pytorch/blob/main/aten/src/ATen/native/TensorIteratorReduce.cpp) explicitly selects serial iteration when `get_num_threads() == 1`. Still establish the callback shape and invocation count separately. Parallel scalar-output reduction introduces a second reduction over thread-local partials.

Until dispatch and invocation are verified, claim accuracy of **the identified inner reduction path in a pinned wheel**, conditional on its entry contract. Conformance testing supports the connection to Python.

### Expected bound

**High confidence in the order, medium in the following conservative constant until formalized.**

Let

\[
B=2^{\max(4,\lfloor\lceil\log_2(\max(1,m))\rceil/4\rfloor)}.
\]

A candidate maximum addition depth is

\[
D=3B+\lfloor m/B^3\rfloor+18.
\]

The first three levels accumulate at most \(B\) contributions each. The highest level never resets and receives \(\lfloor m/B^3\rfloor\) contributions. The extra 18 covers final cascade merging, paired vector tails, accumulator merging, horizontal folding and output accumulation.

Since \(m\le8B^4\), the depth is \(O(n^{1/4})\). For finite inputs, gradual underflow, no overflow and \(Du<1\), target

\[
|\widehat S-S|\le
\frac{Du}{1-Du}\sum_i|x_i|,
\qquad u=2^{-24}.
\]

Thus the first-order error coefficient is **\(O(u n^{1/4})\)**. Calling this logarithmic pairwise summation would be incorrect. Same-format FP addition with gradual underflow is particularly convenient because subnormal exact sums are representable.

The general tree-height analysis is established mathematics, including [Hallman and Ipsen](https://arxiv.org/abs/2203.15928). I found no published derivation specific to this PyTorch implementation. Its formal connection to compiled code is the stronger contribution.

I would keep sum as flagship, with a simple ATen elementwise addition as extraction fallback.

## 3. No ARM machine

**Keep AArch64. Split computation. High confidence.**

| Rank | Option | Recommendation |
|---|---|---|
| 1 | Laptop + GitHub Actions ARM | Start here |
| 2 | Intermittent Graviton or Hetzner CAX | Interactive debugging and controlled hardware |
| 3 | Oracle A1 | Useful if available. Current free allowance is [2 OCPU / 12 GB](https://docs.oracle.com/en-us/iaas/Content/FreeTier/freetier_topic-Always_Free_Resources.htm) |
| 4 | Borrowed Apple Silicon Linux VM or Pi 5 | Fine for NEON testing |
| 5 | Permanent large ARM VM | Unjustified initially |

Lean proofs, binary extraction, disassembly, cross-compilation and emulated execution can run on x86. Real ARM is necessary for independent hardware validation, native wheel conformance and observing actual dispatch.

Budget **10–30 ARM runner-hours initially**, including debugging and repeat runs. This is an unbenchmarked estimate. Generate expected results on x86 and batch hardware comparisons.

Use `ubuntu-24.04-arm`, [free for public repositories](https://docs.github.com/en/actions/reference/runners/github-hosted-runners), or [approximately $0.005/minute](https://docs.github.com/en/billing/reference/actions-runner-pricing) beyond private allowances. That gives **$0–9** for those runner-hours. Measure laptop peak RSS immediately. Rent additional x86 RAM if necessary.

**Important correction to round 1.** The recently released [lean-hardware-float](https://github.com/kim-em/lean-hardware-float) provides bit-exact scalar x86 and AArch64 arithmetic, including MXCSR and flags. [The author's announcement](https://kim-em.github.io/blog/2026-12-14-floating-point-bit-for-bit/) also confirms newer Lean core float semantics. Reconsider the earlier blanket opacity claim.

This improves x86's prospects considerably. AVX instruction semantics, lane behavior, decoding, binary execution and integration remain substantial work. I would provisionally budget 4–10 additional weeks for a restricted x86 path, with low confidence.

## 4. Changes to `OPERATING_PLAN.md`

Keep 22 weeks, redistribute them.

| Weeks | Deliverable |
|---|---|
| 1–2 | Wheel extraction, scalar rounding bridge spike, symbolic loop, NEON FADD, historical commit comparison |
| 3–6 | Binary32 addition bridge, hardware validation, generic reduction-tree theorem |
| 7–10 | Scalar and multi-accumulator loops, cascade coverage and depth |
| 11–15 | NEON cascade, tails, actual ATen binary refinement |
| 16–18 | Historical replay, compiler change, agent repair, mutation experiments |
| 19–22 | Evaluation, independent replay, artifact and paper |

Cut AXPY, dot, FMA, conversions, transcendental functions and the contraction-flag matrix from the critical path. Add `lean-hardware-float` to Phase 0 compatibility testing. I rechecked AlphaProof's [SIMD evaluator](https://github.com/google-deepmind/code-verification/blob/main/arm64-semantics/AsmCore/Pure/SimdOps.lean#L413-L527), which still rejects ordinary vector FADD.

**The decisive Phase 0 gate** should include identifying a tractable wheel control-flow region and demonstrating proof replay after a small implementation change. If extraction fails, use the historical translation units and explicitly narrow the publication claim.

I inspected the supplied files and upstream sources, but did not build Lean dependencies, disassemble a wheel or benchmark hardware. No files were modified.
