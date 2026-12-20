# Fable round-2 review (2026-12-21): proof-driven development, torch.sum, no ARM machine

Final report of a Claude Fable reviewer (web lookups; nothing built), lightly condensed.

## 1. Proof-driven development (PDD)
- Shifts the centre of gravity: PDD needs evidence that proofs survive change cheaply.
- Keep binary level (no usable Lean semantics for C++ or FP LLVM IR; medium confidence), but layer it:
  - **L1** algorithm model: pure Lean summation tree as a function of n, lanes, ilp_factor,
    tail_ilp_factor, level_power; binary-independent.
  - **L2** T2 error bound on L1, proved once, survives recompilation.
  - **L3** T1: binary bytes compute L1 bit-exactly; redone per binary; the part agents must repair.
- Artifact must show: a re-proof matrix (one frozen statement × 6–10 binaries: 3–4 released aarch64
  wheels + TU built with 2 compilers × 2 opt levels; per binary agent time, tokens, human interventions,
  proof-line reuse); replay of real SumKernel.cpp commits (aarch64 ilp_factor=8 change, Map policies);
  the gate failing correctly (-ffast-math build or level-logic mutant → CI red with a counterexample);
  spec-first once; CI jobs for replay, axiom allowlist, comparator, ARM conformance.
- Claim PDD for one kernel family with measured repair cost, not "for PyTorch".

## 2. torch.sum flagship
- Good: only FP add, no callees, real algorithmic structure, aarch64-specific code, a docstring claim
  ("without loss of precision") a theorem can sharpen.
- Difficulties: verification boundary is the `loop` lambda called through TensorIterator (anonymous
  namespace, may be inlined/cloned — confirm in Phase 0); five layout branches → scope headline to
  contiguous 1-D full reduction (`vectorized_inner_sum`); runtime level_power and the `(i & mask)` promotion
  loop → invariant relating 4 accumulator levels to binary digits of i (main intellectual work); 8 vector
  accumulators, tail in steps of 2, fold 8→2, scalar tail order; +0 start so all −0 input gives +0; NaN
  payload and FPSR; size0 < 4 scalar path; compiler unroll/spill differences; multithreading via
  parallel_reduce above the grain size → prove the callback, scope to 1 thread or n < grain size, list
  TensorIterator in TRUSTED.md.
- Expected bound (own derivation, unchecked): not O(log n). Depth h ≈ 11·m^(1/4) + 15 with m = n/32 per
  stream, so |err| ≤ γ_h Σ|x_i| with h = O(n^(1/4)); for m < 2^20 level 3 grows linearly as m/4096.
- Known? Corollary of Higham's tree depth bound / blocked summation (Blanchard–Higham–Mary); no published
  bound for PyTorch's specific cascade found (medium-low). T2 alone is not a contribution; the value is L3
  plus repair evidence.
- No better flagship; follow-ups in the same file: nansum, Abs/Square map variants.

## 3. No ARM machine
- Strictly needs ARM: hardware cosim of ~10–20 instruction forms, running the aarch64 wheel. ~20–60
  machine-hours total plus CI minutes. Disassembly, cross-compilation, proving, QEMU-user runs work on x86.
- Ranking: (1) GitHub Actions ubuntu-24.04-arm (free public; private since 2026-01-29, 2 vCPU, plan
  minutes) — doubles as the PDD CI gate; (2) hourly cloud ARM stopped when idle; (3) Hetzner CAX41
  (~€49/mo, availability reports mixed; 32 GB too small for parallel proving); (4) Raspberry Pi 5 16 GB;
  (5) Oracle A1 free tier (unreliable capacity); (6) QEMU-user smoke only; (7) switching to x86-64 — not
  recommended: sail-x86 (arXiv 2611.40606) → Lean via SafeJIT is SSE2-only with 164 opaque FP externs,
  4–8 weeks high risk.
- SVE: Graviton4 / GitHub runners are SVE-128, Ampere N1 none → DEFAULT NEON path with ilp_factor 8 if
  SVE256 dispatch needs 256-bit VL. Verify with torch.cpu.get_capabilities() and wheel symbols.
- Recommended: Phase 0 $0 (laptop + GitHub ARM runners; laptop 27 GB vs AlphaProof 15–34 GB peaks → one
  heavy Lean process at a time, measure first); after Gate 0 an on-demand Graviton4 r8g.4xlarge (16 vCPU,
  128 GB, ~$0.95/h, ~$200–250/month at ~200 h); or any x86 64–128 GB box for Lean + GitHub runners/CAX
  for cosim.

## 4. Plan changes
- Staged compute instead of 24/7 r8g.8xlarge.
- Phase 0: locate/disassemble the sum callback in the aarch64 wheel and check its instruction forms
  against AlphaProof's decoder (NEON three-register FADD extension now on the critical path); SVE256
  dispatch and wheel compiler; write L1 for vectorized_inner_sum and diff-test it bit-exactly vs torch.sum
  on ~10⁶ inputs (QEMU then GitHub ARM runner); measure laptop RSS.
- Schedule around the flagship: scalar add → 1-acc sum → 8-acc NEON sum → cascade invariant → wheel
  callback. Drop dot, axpy, fused/unfused from the critical path.
- Reserve weeks 17–20 for the re-proof matrix and commit replay.
- Claims rule: headline scoped to single-thread, contiguous, float32, DEFAULT capability.
- Fallback: L1+L2+T1 for the TU-compiled kernel with the repair matrix across compilers.
