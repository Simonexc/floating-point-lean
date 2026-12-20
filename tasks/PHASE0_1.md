# Task brief: Phase 0 and Phase 1 (VM session)

Written 2026-12-21 by the orchestrating session for the Claude Code session on the VM. The project
owner approved running Phase 0 and then Phase 1 without waiting at Checkpoint 0, because they may be
away. **Stop at Checkpoint 1**, or earlier if a stop rule in section 4 fires.

## 0. Read first

1. `PLAN.md`: goals and the non-negotiable rules (section 2). They all apply, with the clarifications
   in section 1 below.
2. `OPERATING_PLAN.md` (revision 2): the plan you are executing. Sections 0–4 define the proof-driven
   development (PDD) framing, the `torch.sum` flagship and its scope, the three proof layers, and the
   schedule.
3. `reports/reviews/*.md`: four independent reviews. They contain concrete leads, file paths in
   AlphaProof Code, and known gaps. Read them; don't rediscover.
4. `TRUSTED.md`, `LOG.md`, `VERSIONS.md`, `tests/fp_cosim/`, `ci/`, `.github/workflows/ci.yml`.

## 1. Rules for this session

- **Git.** You are already configured as `Szymon Trochimiak <szymon.trochimiak@outlook.com>`.
  - Make small, focused commits.
  - **No `Co-Authored-By` line, and never mention Claude or AI in commit messages.**
  - Push only to branch `vm/work` with `git push vm HEAD:vm/work`. Never push to `main`, never
    force-push, and never delete branches other than `ci-results/*`.
  - The orchestrator merges `vm/work` into `main` after review.
- **Statements.** You may draft statements: specs, contracts, T1/T2 statements and bridge theorem
  statements. Put each in its own `Spec/` or `Statements/` file with a header line
  `-- STATUS: PROPOSED (not approved)`. Proofs against proposed statements are fine. Statements become
  frozen only when the owner approves them at Checkpoint 1.
  - **Never weaken a statement to make a proof go through.** If one is wrong, write a new proposed
    version and record why in `LOG.md`.
- **Trust.**
  - No `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `extern` or new `axiom` in
    accepted Lean code. `lake exe axiom_audit` and `ci/lint.sh` must pass before every push.
  - Anything you trust goes into `TRUSTED.md` with the test that backs it. Examples: an ISA extension,
    an FPCR assumption, a PyTorch dispatch fact.
- **Vendored code.** Do not edit `vendor/code-verification` (pinned AlphaProof Code). An ISA extension,
  such as an instruction form their evaluator rejects, goes into our own module, e.g.
  `lean/FPLean/Trusted/…`. It is part of the trusted base, so it needs a `TRUSTED.md` entry and
  hardware cosim.
- **Decline rather than guess.** If an instruction or feature is not modelled, say so in the report.
  Do not approximate it.
- **Logging.** Keep `LOG.md` current. Each work session gets a plan and an account of what was tried and
  what failed. Each proof records wall-clock hours, approximate tokens and number of attempts.
- **Reviews.** At the end of Phase 0 and Phase 1, ask Fable for an independent critical review of the
  report and the proposed statements: use the Agent tool with `model: "fable"`, give it the files, and
  say "do not flatter". Save its answer in `reports/reviews/`. Codex (Astra) is not available on this
  VM; the orchestrator will run that review.
- **Bias to evidence.** When a proof fails repeatedly:
  1. first run the conformance or cosim test, because the model or statement may be wrong;
  2. then look for a missing lemma;
  3. only then work harder on the proof.

## 2. Environment

- **VM:** x86-64 AMD EPYC Genoa, 64 vCPU, 251 GB RAM, 2 TB disk, sudo, Ubuntu 24.04.
  - Installed: elan (`lean-toolchain` pins v4.36.0), clang, lld, llvm, gcc,
    `aarch64-linux-gnu-gcc`/`g++`/`binutils`, `qemu-aarch64`, MPFR/GMP, python3.
  - Install whatever else you need, for example with `pip --user` or `apt`.
- **Memory.** AlphaProof reports 15–34 GB peaks per heavy Lean process.
  - Run at most about 6 heavy Lean processes at once.
  - Measure peak RSS with `/usr/bin/time -v`.
  - Use `set_option Elab.async false` in heavy files for predictable memory.
  - The kernel keeps every intermediate of a declaration until the declaration ends, so split big
    declarations.
- **Long jobs.** Run them under `nohup` or a separate tmux window, keep logs under `.lake/work/`
  (gitignored), and make scripts resumable.
- **Real ARM hardware: there is none on the VM.** The only real ARM is the GitHub Actions runner
  (`ubuntu-24.04-arm`, Arm Neoverse-N2 with SVE; PyTorch 2.16 picks capability `SVE128` there). To use it:
  1. Commit a script `ci/arm_experiments.sh` (executable). It gets the output dir as `$1` and has
     150 minutes and a fresh runner with gcc and python3; install torch from the CPU wheel index, as
     the existing probe step does.
  2. Push to `vm/work`. CI runs on every push.
  3. Find the run: `curl -s "https://api.github.com/repos/Simonexc/floating-point-lean/actions/runs?head_sha=$(git rev-parse HEAD)"`
     is unauthenticated, limited to 60 requests per hour, so poll at most every 3 minutes.
  4. When the run finishes, read its outputs from branch `ci-results/run-<run_id>-<attempt>`:
     `git fetch vm 'refs/heads/ci-results/*:refs/remotes/vm/ci-results/*'`. The ARM job pushes `ci-out/`
     there.
  - Job logs themselves cannot be read without a login, so put everything you need into `ci-out/`.
  - Use QEMU (`qemu-aarch64`) for quick local iteration. It is not a hardware oracle: confirm on the
    runner.
  - Remove `ci/arm_experiments.sh`, or make it cheap, when you don't need it, because it runs on every
    push.

## 3. Phase 0: reconnaissance and the decisive spike

Produce `reports/phase0.md`. Use subagents in parallel for independent items, such as recon versus
spikes.

**0.1 Novelty and citations.**
- Check prior work for *binary-level* floating-point accuracy proofs: PLAN §3.1, RealCake (ECOOP 2022),
  the Lean Zulip, arXiv 2026, and `kim-em/lean-hardware-float` with its Dec 2026 blog post.
- If someone has already done binary-level T1+T2 for real compiled kernels, stop and report (stop rule
  S1).

**0.2 Which `torch.sum` code really runs.**
- Pin PyTorch 2.16.0+cpu aarch64, the version the runner installed. Record `torch.version.git_version`.
- Download the aarch64 wheel on the VM and find the sum-kernel code for each CPU capability
  (DEFAULT/NEON, SVE128, SVE256 if present).
- Disassemble it with `llvm-objdump --mattr=+sve,+sve2`, identify the reduction callback and the inner
  loop, and list every instruction form used.
- Read the matching `SumKernel.cpp` and `cpu/Reduce.h` at that commit.
- Determine the dispatch:
  - which variant runs on Neoverse-N2 and on Graviton;
  - whether `ATEN_CPU_CAPABILITY=default` forces the NEON variant;
  - whether the callback is a clean function that a symbol, ELF load or `placed` load can reach.
- Check each instruction form against AlphaProof's decoder and evaluator (`Arm64/Trusted/ISA/*`,
  `AsmCore/Pure/SimdOps.lean`, `SveEval*`). Mark each form as supported, rejected, or missing.
- **Decide the flagship variant.**
  - Prefer the variant that really runs on current Arm servers (SVE128) if AlphaProof supports its
    instructions.
  - Otherwise, the DEFAULT/NEON variant under `ATEN_CPU_CAPABILITY=default`, stating that scope
    honestly.
  - Record the reasoning.

**0.3 Scalar rounding bridge spike (the decisive experiment).**
- State and prove, or reach a clear partial result for, the binary32 `fpAdd fpFormat32 .RNE` real
  rounding lemma, for finite operands and a finite result: the decoded result equals
  round-to-nearest-even of the exact real sum, and |δ| ≤ u = 2⁻²⁴ relative error. Account for
  underflow: with gradual underflow the sum of two binary32 numbers is exact when the result is
  subnormal.
- Then the special cases (zeros and signed zero, infinities, NaNs) as bit-level facts.
- Try the library options and report what worked:
  - FloatLib (`lean-dojo/FloatLib`, on Lean 4.37: does it build on 4.36?);
  - our own lemmas over AlphaProof's dyadic definitions, with Mathlib;
  - `lean-hardware-float`, if relevant.
- Measure time and RSS.

**0.4 Binary-level spikes with AlphaProof's ProofLib.**
- Build `prooflib-arm64` (`vendor/code-verification/arm64-semantics/ProofLib/Arm64`). You may need to
  add it as a path `require` in `lakefile.toml`.
- (a) Compile `float add(float a, float b)` (clang `-O2 --target=aarch64-linux-gnu`) and prove T1 for
  the binary: the result register equals `fpAdd` of the argument registers, with the
  calling-convention frame. Use AlphaProof's own case studies and tests as templates.
- (b) Compile a 1-accumulator `float sum(const float *x, size_t n)` (`-O2 -fno-vectorize
  -fno-slp-vectorize`) and prove T1 for **all n**, using a loop invariant over symbolic `n`. If this is
  out of reach in Phase 0, report exactly where it is stuck.
- (c) A small proof-repair demo: change one compilation detail, for example `-O1` versus `-O2` or an
  unroll pragma, and measure how much of (b)'s proof needs changing.

**0.5 Schedule model (L1) for the flagship variant, plus conformance.**
- Write in Lean an executable model of the exact order of additions of the chosen variant's
  contiguous 1-D inner sum. It is a function of `n`, lanes, accumulators, `level_power` and the tail
  handling, built only from `fpAdd`.
- Test it bit-exactly against `torch.sum` on the ARM runner, single-threaded
  (`torch.set_num_threads(1)`), with at least 10⁶ random inputs. Cover lengths including `n < 4`,
  `n < 32`, every value of `n mod 32` and `n mod 8`, and lengths where `level_power` changes; use
  special values too.
- Any mismatch means the model is wrong: fix it before going further.

**0.6 The report (`reports/phase0.md`) answers:**
- the ISA model choice and its gaps;
- the IEEE/rounding approach;
- which torch variant, with its instruction list and support status;
- the bridge-spike result;
- the binary spikes with costs;
- the L1 conformance result;
- the FZ policy (does PyTorch set FZ by default? `torch.set_flush_denormal` is off by default: check);
- the novelty result;
- revised estimates for each phase;
- **GO / NO-GO**;
- Fable's review.

Commit it, push to `vm/work`, and write a short summary at the top of `LOG.md`.

## 4. Continue to Phase 1, or stop?

**Continue to Phase 1 automatically if all of these hold:**
- (G1) T1 for scalar `add` (0.4a) is proved.
- (G2) The rounding-bridge spike is proved, or the remaining gap is a clearly bounded lemma list.
- (G3) The chosen torch variant needs at most about 15 unsupported instruction forms, and each can be
  modelled from Arm ASL and cosimmed on the runner.
- (G4) No stop rule fired.

**Stop, write the reason at the top of `reports/phase0.md`, and wait for the owner if any of these
holds:**
- (S1) Prior work already does this.
- (S2) AlphaProof Code cannot load or execute the binaries.
- (S3) The flagship needs unsupported FP semantics that cannot be cosimmed, such as FPCR ≠ 0 at runtime.
- (S4) Neither torch variant can be extracted from the wheel or reasonably reproduced from the
  translation unit.
- (S5) Any decision that changes the project's scope or claims beyond what `OPERATING_PLAN.md` says.

When stopped, keep doing safe, reversible groundwork that will be needed either way, such as the
cosim harness generalisation and the lemma library. State in `LOG.md` that it is groundwork.

## 5. Phase 1: bridge and walking skeleton (stop at Checkpoint 1)

Produce `reports/phase1.md`.

1. **Bridge for every FP instruction form the flagship uses**, plus scalar `FADD`. For each form:
   - a theorem relating AlphaProof's semantics (or our trusted extension) to the real-rounding lemma
     family, under FPCR = 0 (RNE, FZ = 0, DN = 0), with special values exact;
   - or, where only a trusted extension exists, a `TRUSTED.md` entry backed by cosim.
   - Do binary32 first.
2. **Cosim harness generalisation** (`tests/fp_cosim/`).
   - Cover each instruction form the flagship uses, including vector or SVE forms and horizontal
     reductions.
   - Inputs: TestFloat-style directed vectors (ties, subnormal boundaries, NaN payloads, signed zeros,
     overflow edges) plus seeded random, at least 10⁷ cases per form on hardware.
   - Do not commit 10⁷-line files: generate cases from a seed on both sides and compare digests or
     chunked diffs, keeping mismatches in `ci-out/`.
   - The model side may run on x86, or be built on the runner if it does not need Mathlib.
   - Any mismatch blocks progress.
3. **Generic T2 lemma** (layer L2): for any summation tree of depth h over binary32 RNE addition,
   with no overflow, |ŝ − s| ≤ γ_h · Σ|xᵢ|, where γ_h = h·u/(1 − h·u). Gradual underflow must be
   handled, not assumed away. Reuse FloatLib or Mathlib where possible, and prove non-vacuity
   witnesses.
4. **Walking skeleton, end to end:** T1 for all `n` plus T2 for the 1-accumulator scalar `sum` binary
   from 0.4b, composed into a single theorem: binary → real-number error bound. Include non-vacuity
   witnesses (a non-empty input, more than one iteration) and state termination and absence of faults.
5. **Proposed contract for the flagship** (`lean/FPLean/Kernels/TorchSum/Spec*.lean`, PROPOSED). It
   covers:
   - the real sum;
   - the accuracy budget in closed form (the depth bound from the reviews: D ≈ 3B + ⌊m/B³⌋ + 18 —
     verify it against your L1 model);
   - admissible inputs;
   - memory footprint;
   - scope: single thread, contiguous, float32, chosen capability, FPCR = 0.

   Also prove the L1 depth lemma if you get that far. This is for owner approval at Checkpoint 1.
6. **Mutation smoke:** five mutants of the walking-skeleton binary or model. For each, give a concrete
   counterexample input showing it is wrong, not just a failed proof.
7. `reports/phase1.md`:
   - results table;
   - the trusted base delta;
   - cosim numbers;
   - proof costs;
   - open problems;
   - the proposed statements, listed for approval;
   - Fable's review.

   Commit, push to `vm/work`, update `LOG.md`.

**Then stop (Checkpoint 1).** Do not start Phase 2. Print a short final message saying where the
reports are.
