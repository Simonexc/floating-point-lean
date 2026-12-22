# Operating plan for PLAN.md (revision 2)

This revision was written on 2026-12-21 by Claude Opus 5.5. It builds on PLAN.md, the lessons from
`chess-lean-proofs`, and two review rounds by Fable and Codex GPT-6.3 Astra, all saved in
`reports/reviews/`. PLAN.md stays the authority on rules. This file says how I will run the project and
what I propose to change. Nothing here takes effect until you approve it.

## 0. Goal

**The long-term goal is proof-driven development (PDD): proofs act as a development gate, the way tests
do.** This project is the first step. Take one real PyTorch kernel family. Give it a frozen accuracy
contract. Prove that the shipped ARM binary meets the contract. Then show that when the code or compiler
changes, agents can repair the proofs cheaply, and that a wrong change turns CI red with a concrete
counterexample input.

Both reviewers agree that what matters is the cost of the second verification, not the first. The first
shows the approach is feasible. The second shows that proofs can be part of development.

## 1. Main target: `torch.sum` (float32, CPU, AArch64)

We picked it because:
- It uses only floating-point addition: no callees and no transcendental functions.
- Its algorithm is not trivial: a 4-level cascade whose block size depends on `n`, with 8 vector
  accumulators.
- It has ARM-specific code.
- Its docstring says "without loss of precision", and a theorem can make that claim precise.

**Expected result** (both reviewers derived it independently; still to be formalised):
- With u = 2⁻²⁴, the error satisfies |ŝ − s| ≤ (Du / (1 − Du)) · Σ|xᵢ|.
- D is the addition depth, about 3B + ⌊m/B³⌋ + 18, where m = ⌊n/32⌋ and B = 2^max(4, ⌈log₂ m⌉/4).
- So the error coefficient grows like **O(u·n^¼)**. That is not logarithmic, so it would be wrong to call
  this pairwise summation.
- The general theory of error versus tree depth is textbook (Higham; Hallman–Ipsen). Nobody has published
  this bound for PyTorch's code. The new contribution is the proof about the binary plus the evidence that
  the proofs survive change.

**Scope of the headline claim:**
- contiguous 1-D input reduced to a single value (`vectorized_inner_sum`);
- one thread (`TensorIteratorReduce` iterates serially when `get_num_threads() == 1`);
- float32;
- the default ARM code path (no SVE256);
- default rounding and no flush-to-zero (default FPCR);
- a pinned wheel;
- `TensorIterator` dispatch is trusted, and that is stated.

It does not cover "torch.sum" in general. Later additions in the same file are `nansum` and the
Abs/Square map variants, which reuse most of the proof.

**A real change to replay:** PyTorch commit
[5ee61255](https://github.com/pytorch/pytorch/commit/5ee6125583eb6ac5c0bed805c34412c56614e57f)
(Sep 2026) changed exactly the ARM accumulator and tail logic in this kernel (`ilp_factor` 8, tail 2).
1. Verify the parent commit.
2. Replay the change and repair the proofs.
3. Repeat for a compiler upgrade.
4. Do it once more for a deliberately wrong optimisation, which must fail with a counterexample.

Astra also gives an 8-element input that the old and new orders sum differently (1 vs 0); this is not
checked yet. Both answers satisfy the error contract. **This is why the contract has to be about accuracy,
not bit-for-bit equality across revisions.**

## 2. Three proof layers

| Layer | What it is | When it changes |
|---|---|---|
| **Contract** (frozen) | The real-number sum, the accuracy budget, which inputs are allowed, memory safety, termination | Only with your approval |
| **Schedule model** (versioned and reviewed) | A Lean function that gives the exact order of additions: chunking, lanes, accumulators, tails. A general theorem turns any such order into an error bound | When the algorithm changes |
| **Binary refinement** (versioned; agents repair it) | Proof that the compiled bytes compute exactly what the schedule model says, bit for bit (T1) | On every recompile; this is the layer agents repair |

The freeze rule from revision 1 changes: freeze the contract and the trusted foundations (ISA model,
FP definitions). Version the schedule models and binary bytes, and review every change to them.
`lake comparator` checks this, and every theorem gets non-vacuity witnesses.

Later, an untrusted analyser (based on LLVM IR or disassembly) could propose schedules and loop
invariants for Lean to check. Formal C++ or LLVM semantics are out of scope.

## 3. Tools

- **ISA model:** AlphaProof Code `arm64-semantics` (Lean 4.36). Its scalar floating point is bit-exact.
  Its SIMD evaluator rejects the ordinary vector `FADD`, so **a small NEON `FADD` extension is on the
  critical path from week 1**. It must be backed by hardware cosim and recorded in TRUSTED.md, unless the
  proof can be done.
- **IEEE / rounding library:** decided by the Phase-0 spike. The candidates are:
  - FloatLib, which already has tree-depth bounds;
  - our own small lemma set on top of the ISA definitions;
  - **lean-hardware-float** ([kim-em](https://github.com/kim-em/lean-hardware-float), Dec 2026). It
    offers bit-exact scalar x86 and AArch64 arithmetic with MXCSR and flags. It is new and not yet checked
    by me.
- **Assurance checks:** an axiom allowlist (not a blocklist, since `bv_decide` adds per-proof native
  axioms), `lake comparator`, `leanchecker`, nanoda on the final artifact, and TestFloat-style directed
  vectors in cosim. Each mutant must come with a concrete counterexample input.

## 4. Schedule (22 weeks)

| Weeks | Deliverable | Gate |
|---|---|---|
| 0 | Setup: pinned toolchain, CI guard rails, GitHub ARM runner job, measure laptop RAM use | |
| 1–2 | **Phase 0, the decisive spike** | 🛑 0 |
| 3–6 | Bridge for binary32 add, hardware validation, general error-vs-tree-depth theorem | 🛑 1 |
| 7–10 | Scalar and multi-accumulator loops for any `n`; cascade coverage and depth invariant | |
| 11–15 | NEON cascade with tails; T1 for the actual ATen binary (wheel or translation unit) | 🛑 2 |
| 16–18 | **PDD experiments:** historical commit replay, compiler upgrade, agent repair, wrong-change and mutation tests | 🛑 3 |
| 19–22 | Evaluation, independent replay, artifact, paper | |

Phase 0 (weeks 1–2) consists of:
- find and disassemble the sum callback in the aarch64 wheel, list its instruction forms, and compare
  them with what the decoder supports;
- determine SVE256 dispatch and the wheel's compiler;
- scalar rounding-bridge spike;
- one symbolic loop;
- write the schedule model of `vectorized_inner_sum` in Lean, then test it bit-exactly against
  `torch.sum` on 10⁶ inputs (QEMU first, then real ARM);
- a small proof-repair demo after a small code change;
- compatibility test of `lean-hardware-float` and FloatLib.

Weeks 16–18 are reserved for the PDD experiments and must not be absorbed by overruns.

**Cut from the critical path:** axpy, dot, FMA, conversions, transcendentals, the contraction-flag
matrix, Rust, binary64, SVE, and x86 (a second ISA is future work: "same contract, second ISA").

**Fallback:** if extracting the kernel from the wheel fails, verify the kernel compiled from PyTorch's
translation units with PyTorch's flags, across two compilers and the historical commits. That is still a
PDD paper, with a narrower claim.

**What the paper reports:**
- theorem reuse and proof lines changed per revision;
- the rate of repairs completed without help, and the number of human interventions;
- CI time, tokens and cost;
- failed repairs, compared with plain proof replay;
- the proved bound against the largest observed error.

## 5. How I will work

The setup carries over from revision 1:
- this laptop session orchestrates;
- a long-lived Claude session in tmux runs queued task briefs on a compute box;
- subagents run proofs in parallel, limited by RAM;
- Fable and Astra review before each freeze, before each claim, and when a proof is stuck;
- when something fails: conformance test first, then look for a missing lemma, then work harder on the
  proof;
- chess lessons: pin the toolchain, split large declarations, run `Elab.async false` in heavy files,
  keep logs out of the scratchpad, report cold benchmarks with CPU and wall time separately.

New in this revision: the **GitHub Actions ARM job is the PDD gate**. It runs proof replay, the axiom
allowlist, the comparator and ARM conformance tests on every push.

## 6. Compute, given no ARM machine

Only a little of the work needs real ARM: hardware cosim of about 10–20 instruction forms, and running the
aarch64 wheel (conformance tests and checking which dispatch path runs). That is about **10–60 machine
hours in total**, plus CI minutes. Everything else runs on x86: Lean proofs, disassembly,
cross-compilation, and QEMU smoke tests.

| Stage | Setup | Cost |
|---|---|---|
| Phase 0 | Laptop plus **GitHub Actions `ubuntu-24.04-arm`**. It is free for public repos, about $0.005/min beyond the private allowance, and also serves as the CI gate | $0–10 |
| If the laptop's 27 GB is the bottleneck | AlphaProof reports 15–34 GB peaks per Lean process, so the laptop runs about one heavy process at a time. Rent a high-memory box on demand, stopped when idle. A Graviton4 `r8g.4xlarge` (16 vCPU, 128 GB, ~$0.95/h) handles both Lean and ARM; any x86 box with 64–128 GB also works for Lean | ~$200–250/month at ~200 h |
| Optional | Raspberry Pi 5 (16 GB) or an Apple Silicon Mac running a Linux VM, as an interactive NEON oracle. Hetzner CAX or Oracle A1 if available (both unreliable) | one-off |

Not needed: a 24/7 large ARM VM, a GPU, or switching to x86. That last one would cost 4–10 weeks of
ISA-model work, even with `lean-hardware-float`.

## 7. Decisions

Decided 2026-12-22, Checkpoint 1 (`reports/decisions/2026-12-22-checkpoint1.md`; applied by
`tasks/CP1_APPLY_DECISIONS.md`, see `reports/phase1.md` §14):
- The approved statements are listed in `ci/approved_statements.txt` and frozen by the owner-controlled
  ref `refs/heads/approved/cp2` (since Checkpoint 2; before that, `approved/cp1`). Ruleset 30173553 on `refs/heads/approved/**` has **no bypass actor**:
  while it is in force nobody can create, move or delete these refs, the VM's deploy key included.
  CI job `approved-statements` (`ci/check_approved.sh`) compares the files and recorded theorem types
  that the **ref's** copy of the manifest lists with HEAD, and fails on any difference, a missing ref or
  any error.
- **Changing an approved statement needs a new owner-created ref `approved/cpN`.** An agent may propose
  such a change (as a new PROPOSED file or a reviewed diff), but it cannot make it pass CI: the owner
  reviews it, edits the ruleset (repository settings or API) to create `approved/cpN` at the approving
  commit, restores the ruleset, and the comparator is pointed at that ref
  (`APPROVED_REF` in `.github/workflows/ci.yml`).
- Full-regeneration markers are workflow-run artifacts `model-full-ok-<sha>`, not branches (decision 12;
  GitHub could not restrict the marker branches to GitHub Actions on a user-owned repository).

Decided 2026-12-21:
- Commits carry no co-author line and do not mention Claude (PLAN rule 8).
- The repo goes public, so GitHub ARM runners are free and act as the CI gate.
- A 256 GB VM will be rented. Recommended: **AWS Graviton4 `r8g.8xlarge`** (32 vCPU, 256 GiB,
  Ubuntu 24.04 arm64, 500 GB gp3). It is real ARM, so the same box runs Lean, parallel proof agents,
  hardware cosim and the aarch64 wheel. If the provider has no ARM, any 256 GB x86 box works for Lean,
  and the GitHub runners do the ARM side.

Still open, unless you object, I proceed with these:
- The PDD framing, `torch.sum` as the main target, and the three-layer freeze rule (sections 0–2).
- FZ=1 out of scope unless Phase 0 shows PyTorch needs it.
