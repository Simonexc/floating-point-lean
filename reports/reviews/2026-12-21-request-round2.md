# Round 2 review request

Context files here: PLAN.md (original plan), OPERATING_PLAN.md (my revised plan after round 1),
round1_fable.md and round1_astra.md (your/the other reviewer's round-1 answers), SumKernel.cpp (PyTorch
main, aten/src/ATen/native/cpu/SumKernel.cpp). Do not modify files. Be critical; mark confidence and
anything unverified.

## What changed since round 1

1. **The user's overarching goal** (their words): "remember the overarching goal - we want to move towards
   proof driven development. I think proving parts of PyTorch are really good step for that."
   I read "proof-driven development" as: proofs become a development gate like tests (spec first; code,
   compiler flags or PyTorch commits change; proofs are re-run / repaired, ideally by agents, in CI), not a
   one-off heroic verification.
2. **Proposed flagship: `torch.sum` (float32, CPU).** SumKernel.cpp: `cascade_sum` → `multi_row_sum`,
   `num_levels = 4`, `level_power = max(4, CeilLog2(n)/4)`, interleaved accumulators (`ilp_factor` 4/8,
   aarch64-specific `#if defined(__aarch64__) && !defined(CPU_CAPABILITY_SVE256)` → 8 and tail 2),
   `Vectorized<acc_t>`, only `+`. Headline: "the shipped torch.sum binary is within a proven,
   n-parametric error bound of the real sum". Toy kernels become stepping stones (scalar add → 1-acc sum →
   multi-acc → cascade).
3. **Hardware constraint:** the user has **no ARM machine**. Laptop: x86-64 WSL2, 16 threads, 27 GB RAM.
   They did not say whether renting cloud ARM is acceptable. My candidate alternatives:
   - Split the work: Lean proving is architecture-independent (run on laptop or any x86 cloud box);
     only cosim / conformance / running the ARM torch wheel needs real ARM. Disassembly of the aarch64
     wheel and cross-compilation (clang --target=aarch64-linux-gnu) work on x86. QEMU-user for smoke tests.
   - Small/intermittent real ARM: GitHub Actions `ubuntu-24.04-arm` runners (free for public repos),
     Oracle Cloud Ampere A1 free tier (4 OCPU / 24 GB), Hetzner CAX (Ampere, cheap), AWS Graviton or GCP
     Axion or Azure Cobalt by the hour/spot, Raspberry Pi 5, an Apple Silicon Mac running a Linux VM.
   - Switch ISA to x86-64 (AVX2) — but no Lean x86 FP model was found usable in round 1 (Kraken uses
     opaque Float); Sail x86 (from ACL2 x86isa) → Lean is unproven.

## Questions (answer by number, under ~1,300 words total)

1. **Proof-driven development framing.** Does it change the plan? What should the paper/artifact
   demonstrate so it is a credible step toward PDD (e.g. re-proof across PyTorch commits / compiler
   versions / flags, agent proof repair, spec-first workflow, CI integration, proof reuse metrics)? Is
   binary-level still the right level for PDD, or should the development loop work at source/IR level
   (C++ ATen, LLVM IR) with binary-level only as the trust anchor? Be concrete.
2. **torch.sum as flagship.** Good choice for paper value and for PDD? Read SumKernel.cpp: what are the
   real proof difficulties (layout dispatch inner/outer, `n`-dependent cascade, tails, ILP accumulators,
   multithreaded reduction via TensorIterator/parallel_for — can single-thread be honestly scoped)? What
   error bound do you expect (order in n), and is it already known on paper? Any better flagship?
3. **No ARM machine.** Rank the alternatives above (and any you know better) for this project. What
   strictly needs real ARM and how many hours of it? Is "laptop/x86 cloud for Lean + free/cheap ARM for
   cosim" sufficient? Should we reconsider x86-64 as target ISA given the user's hardware — what would it
   cost in ISA-model work? Give one concrete recommended setup with rough cost.
4. **Anything in OPERATING_PLAN.md that should change given 1–3** (schedule, cuts, phase 0 spike).
