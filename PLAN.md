# PLAN: Machine-code verification of floating-point kernels in Lean 4 (incl. PyTorch ATen CPU kernels)

You are a Claude Code agent working on a research project. Read this whole file before doing anything.
Work in phases. **Stop at every checkpoint marked 🛑 and wait for my approval.** Do not skip ahead.

---

## 1. Goal

Prove, in Lean 4, that **compiled machine code** (AArch64 first, x86-64 optional) of floating-point numeric kernels is correct, at two levels:

- **T1 – exact refinement (bit level):** running the binary on any valid input produces exactly the bits that an IEEE-754 Lean model of the algorithm produces.
- **T2 – accuracy (real level):** the IEEE model's output is within an explicit, proven error bound of a real-valued (ℝ, Mathlib) specification.

Composing T1 and T2 gives: *the shipped binary computes the mathematical function up to a proven error bound.*

End target: apply this to a handful of **real PyTorch ATen CPU kernels as PyTorch actually compiles them**.

Nobody has published this combination as of Dec 2026, as far as I know. Phase 0 must re-check that.

---

## 2. Non-negotiable rules

1. **Never weaken a theorem statement to make a proof go through.** Statements live in `Spec/` and `Statements/` files. You may *propose* changes to them, but they only change after I approve. Proofs live in separate `Proofs/` files.
2. **No `sorry`, no new `axiom`, no `native_decide`, no `implemented_by` tricks in accepted proofs.** CI runs `#print axioms` on every top-level theorem. The allowlist is `propext`, `Classical.choice`, `Quot.sound`. Anything else is a failure unless I've explicitly approved it in `TRUSTED.md`.
3. **Every trusted assumption goes into `TRUSTED.md`** with a justification and a test that backs it. Examples: an ISA model, a spec of a called function, an FPCR setting, a calling-convention fact.
4. **Decline rather than guess.** If a kernel uses an instruction or feature the ISA model doesn't support, report it. Don't approximate it.
5. **Pin everything.** Lean toolchain, Mathlib, every Lean dependency, compiler versions, PyTorch commit and build flags. Record them in `VERSIONS.md`.
6. **Differential-test every model before trying to prove anything about it.** If a model disagrees with real execution on any input, fix the model first.
7. **Log cost.** Append wall-clock hours, approximate tokens, and the number of agent attempts per proof to `LOG.md`.
8. **Git:** commit as the repository's configured user (Szymon Trochimiak, GitHub `Simonexc`). Do not add Claude co-author trailers or mention Claude in commit messages. Small, focused commits.

---

## 3. Phase 0 — Reconnaissance and go/no-go (target: 1 week) 🛑

Produce `reports/phase0.md`. Read primary sources: repos, papers, and code, not just abstracts.

### 3.1 Prior work to read and position against
- **Machine-code verification in Lean**
  - AlphaProof Code (Google DeepMind, libsignal on AArch64): https://google-deepmind.github.io/code-verification/ and github.com/google-deepmind/code-verification
  - Kraken (x86-64 and AArch64 in Lean; FFmpeg AAC SBR memory safety): github.com/AeneasVerif/kraken
  - SafeJIT (MSR, Sail-based RISC-V/x86-64): github.com/microsoft/SafeJIT
  - Tacit Research's verified Arm64 machine-code optimizations: tacitresearch.com/blog/proved-faster-machine-code/
  - LNSym (AArch64 symbolic simulation): github.com/ARMNexus/LNSym
  - EqiVM (EVM bytecode refinement proofs by LLM agents): arXiv 2607.26306
- **Floating point in Lean**
  - FloatLib: arXiv 2609.19352
  - FloatSpec (Flocq port): github.com/Beneficial-AI-Foundation/FloatSpec
  - Flean: github.com/MinusGix/flean
  - fp-lean (bit-blasting): github.com/opencompl/fp-lean
  - FLoPS (P3109): arXiv 2602.15965
  - Lean's built-in `Float`/`Float32`, which are opaque to the kernel and therefore unusable for proofs
- **Neural-network and kernel verification**
  - TorchLean (has IEEE binary32 semantics; uses ATen through FFI): arXiv 2602.22631, github.com/lean-dojo/TorchLean
  - "Proving LLM-Generated GPU Kernels Correct and Safe": arXiv 2610.24548. Note that it works at CUDA *source* level, proves exact equivalence rather than error bounds, and keeps transcendentals opaque.
  - ProofWright, Gimlet, VOLTA
- **Classic floating-point verification (non-Lean)**
  - Flocq, VCFloat, LAProof (Kellison & Appel, verified accuracy of linear-algebra C programs in Rocq/VST)
  - Gappa, FPTaylor, Daisy
  - Any published verification of SLEEF or other vector math libraries
- **Novelty check.** Search arXiv, the Lean Zulip, and Leo de Moura's recent slides (leodemoura.github.io) for any 2026 work on *binary-level* floating-point accuracy proofs. If someone has already done it, stop and report.

### 3.2 Questions phase0.md must answer, with evidence
1. **ISA model choice:** Kraken vs AlphaProof Code vs LNSym vs Sail→Lean. For each candidate, check:
   - Which **FP/SIMD instructions** are modelled. Check `FADD`, `FMUL`, `FMADD`/`FMLA` (fused), `FMAX`/`FMAXNM`, `FMIN*`, `FDIV`, `FSQRT`, `FCVT*`, `SCVTF`, `FCMP`/`FCSEL`, `FRINT*`, and vector (NEON) forms. Also check SVE, and on x86-64 the SSE/AVX2/AVX-512 equivalents.
   - Whether **FPCR** (rounding mode, FZ flush-to-zero, DN default-NaN, FZ16, AH) is modelled. On x86-64, the same question for **MXCSR** (DAZ/FTZ).
   - Whether FP semantics follow Arm's ASL pseudocode (`FPAdd`, `FPRound`, …) and how they were validated, e.g. cosimulation on hardware.
   - License, Lean version, how a single function is loaded and verified (ELF symbol, object file?), and how calls to other functions are specified.
2. **IEEE library choice:** FloatLib vs FloatSpec vs Flean vs TorchLean's binary32. Criteria:
   - bit-level encode/decode
   - executable
   - existing error-bound lemmas (relative error of rounding, Sterbenz, FMA error, summation error)
   - Mathlib/Lean version compatibility with the chosen ISA model. **Toolchain conflicts are a known killer**, so check this concretely by trying to build both in one Lake project.
3. **Bridge feasibility:** can the ISA model's FP operation semantics be proved equal to the IEEE library's operations? Or must it be an assumption backed by differential testing? Estimate the effort.
4. **Hardware for differential testing:** what we have. If the host is Apple Silicon, use an arm64 Linux container or VM: native AArch64, ELF binaries, Linux syscalls. The Lean ISA models target Linux ELF, not macOS Mach-O.
5. **Go/no-go recommendation** with a revised estimate for each phase.

🛑 **Checkpoint 0:** wait for my approval of the ISA model, IEEE library, and scope.

---

## 4. Phase 1 — Float foundation: ISA ↔ IEEE bridge (target: 2–4 weeks) 🛑

Deliverables in `Bridge/`:

1. For each FP instruction used later, a theorem or a documented trusted assumption:
   `ISA.exec (FADD s d n m) st = …` equals `IEEE.add (decode (st.V n)) (decode (st.V m))`, encoded back into `d`, **under explicit FPCR conditions**. Default to: round-to-nearest-even, FZ=0, DN=0. Also state what happens when FZ=1, because PyTorch can enable flush-denormal.
2. Cover: add, sub, mul, div, sqrt, fused multiply-add (single rounding!), min/max variants (`FMAX` vs `FMAXNM` NaN semantics), conversions, compares. Do binary32 first, then binary64.
3. **Special values must be exact:** ±0, ±∞, NaN (quiet/signalling, payload or default NaN per DN), subnormals.
4. **Differential test harness** (`tests/fp_cosim/`): run random and edge-case operands (all special values, boundary exponents, subnormals, values near ties) through:
   - (a) real hardware, via a tiny C or assembly harness, and
   - (b) the Lean ISA model + bridge, executed.
   Expect 0 mismatches over ≥10⁷ cases per instruction. Any mismatch blocks progress.
5. Lemma library for T2 work: relative error bound of a single rounding (|fl(x) − x| ≤ u·|x| without underflow, plus the absolute error term with underflow), FMA single-rounding error, Sterbenz lemma, and the standard recursive-summation and dot-product error bounds (Higham ch. 3–4 style, γₙ = nu/(1−nu)). Reuse the library's lemmas where they exist.

🛑 **Checkpoint 1:** show me the bridge theorems, the TRUSTED.md entries, and the cosim results.

---

## 5. Phase 2 — Own toy kernels, end to end (target: 3–5 weeks) 🛑

Write these small kernels in **C and Rust**, compiled for AArch64 Linux. Each gets an IEEE-level Lean model, an ℝ spec, T1 and T2.

| Kernel | Why it's interesting |
|---|---|
| `relu(x[n])` → out | exactness incl. −0.0 and NaN handling (`fmaxf` vs `x > 0 ? x : 0`) |
| `axpy: y = a*x + y` | FMA contraction: does the compiler fuse? T1 must match whatever the binary does |
| `sum(x[n])` | vectorised reduction **reassociates** the sum; T2 must give the bound for the actual association order |
| `dot(x, y, n)` | combines FMA and reassociation; compare with the classic γₙ bound |
| `softmax(x[n])` with a polynomial `exp` | max-subtraction stability, plus an approximation-error-plus-rounding bound for `exp` |
| `layernorm(x[n])` (mean/var, maybe Welford) | cancellation; sqrt and div error |

For each kernel:
1. **Compile matrix:** `{clang, gcc}` for C and `rustc` for Rust, at `{-O0, -O2, -O3}`, with `-ffp-contract={off,fast}` where applicable. **Never use `-ffast-math`** except as a deliberate experiment, where you should show the T1 model changes or the proof fails. Record exact flags.
2. **IEEE model in Lean** that mirrors *the binary's* operation order: tails/remainder loops, vector lane order, horizontal reductions, FMA vs separate ops. One model per distinct compiled schedule is fine. Also note where `-O0` and `-O3` differ numerically.
3. **T1 statement**, emitted by a *non-LLM* scaffold generator (`tools/scaffold/`), with:
   - pre: AAPCS64 calling convention, disjoint input/output buffers with sizes, alignment if required, FPCR state, stack space
   - post: output buffer = encode(model(inputs)); callee-saved registers and SP restored; no writes outside the declared footprint; return to the link register
   - The agent writes only proofs, never statements.
4. **T2 statement:** for finite inputs satisfying stated range conditions (no overflow, optionally no underflow), `|decode(out_i) − spec_ℝ(x)_i| ≤ bound(x, n)`. Bounds must be explicit closed forms, not existentials.
5. **Mutation testing:** inject 10+ plausible bugs per kernel into the binary or its model, e.g. wrong lane, off-by-one tail, dropped FMA, wrong rounding constant, swapped `FMAX`/`FMAXNM`. Every mutant must fail T1.
6. **Proof-reuse measurement:** across the compile matrix, how much of T2 (which is about the model) is reused, and how much of T1 must be redone per binary?

🛑 **Checkpoint 2:** results table (kernel × compiler × flags × {T1 proved?, T2 proved?, hours, tokens}).

---

## 6. Phase 3 — PyTorch ATen CPU kernels (target: 6–10 weeks) 🛑

### 6.1 Scope: what is in and out
- **In (candidates, choose 3–5 in Phase 3.0):**
  - elementwise: `relu`, `add`, `mul`, `clamp`
  - activations: `sigmoid`, `tanh`, `gelu` (erf and tanh approximations)
  - reductions: `sum`, `mean`
  - `softmax` / `log_softmax`
  - `layer_norm`
  - possibly a small direct `conv` path
- **Out:**
  - anything routed to BLAS, oneDNN, MKL, or Apple Accelerate (matmul, linear, most convs). These are too large or closed.
  - CUDA/cuDNN
  - autograd as a whole, the dispatcher, the Python layer
  - multithreaded execution: run with `at::set_num_threads(1)` and verify the serial inner kernel. Document that `parallel_for` chunking is assumed or out of scope.

### 6.2 Steps
1. **3.0 – Recon in the PyTorch source**, at a pinned commit. For each candidate, find:
   - the actual CPU kernel (`aten/src/ATen/native/cpu/*`)
   - the `Vectorized<T>` specialisation used on AArch64 (NEON/SVE)
   - calls into SLEEF or other vector math (`exp`, `log`, `tanh`, `erf`)
   - runtime CPU-capability dispatch, so you know which variant actually runs on our hardware

   Write `reports/phase3_recon.md`. 🛑
2. **Binary extraction.** Prefer, in this order:
   - (a) The function from the official `libtorch_cpu.so` wheel, located by symbol, with all its callees resolved.
   - (b) If (a) is impractical (dynamic linking, PLT stubs, huge callee closure), compile the kernel's translation unit with **PyTorch's exact build flags** (extract them from the build system) into a static object. Then argue, with evidence like byte-identical disassembly of the function, that it matches the shipped code.

   Document which option you used and why.
3. **Callees.** Verify each callee (e.g. a SLEEF `exp` variant) separately and use its proven contract. Or, if out of reach, put its contract in `TRUSTED.md` *and* back it by exhaustive testing (feasible for binary32 unary functions: all 2³² inputs) against a correctly rounded reference such as MPFR. Report the measured max ULP error.
4. **Specs:**
   - IEEE model mirroring the compiled schedule
   - ℝ spec (Mathlib: `Real.exp`, `Real.tanh`, sums, etc.)
   - **conformance check**: the IEEE model vs `torch` called from Python on ≥10⁶ random + edge inputs, bitwise
5. **T1 and T2 as in Phase 2.** For transcendental-based kernels, T2 = polynomial approximation error (prove with Mathlib Taylor/remainder bounds or interval arithmetic) + accumulated rounding error.
6. **Expected interesting findings, which are good paper material:**
   - FMA, vectorisation, or reassociation effects that make PyTorch's CPU result differ from a naive sequential implementation
   - kernels whose provable error bound is much worse than "a few ULP"
   - special-value behaviour (NaN propagation in `max`/`relu`, −0.0) that differs from documentation
   - dependence on denormal flushing

🛑 **Checkpoint 3** after each kernel.

---

## 7. Phase 4 — Evaluation and write-up (target: 3–4 weeks)

- Tables:
  - per kernel: instructions, Lean lines (model / spec / proof), proof time, tokens, agent attempts, trusted-base lines
  - proof reuse across the compile matrix
  - mutation-test kill rate
  - proven error bounds vs observed max error (tightness)
- Threats to validity: ISA model fidelity (and how it was cosim-tested), trusted callee contracts, single-thread restriction, pinned versions.
- Draft `paper/` outline. Candidate venues: CAV, CPP, ITP, FMCAD, ARITH; or ML-venue workshops on verified ML. Recommend one with a rationale.

---

## 8. Repo layout

```
PLAN.md  VERSIONS.md  TRUSTED.md  LOG.md
reports/                 phase reports
lean/
  Bridge/                ISA FP ↔ IEEE theorems
  Lemmas/                rounding / summation / dot-product error lemmas
  Kernels/<name>/
    Model.lean           IEEE-level model (mirrors compiled schedule)
    SpecReal.lean        ℝ specification             (frozen after approval)
    Statements.lean      T1, T2 statements           (frozen after approval)
    Proofs/              agent-written proofs
kernels/<name>/          C / Rust sources, build scripts, exact flags, binaries, disassembly
tools/scaffold/          non-LLM generator for T1 statements from ELF + ABI + footprint
tests/
  fp_cosim/              hardware vs Lean ISA FP differential tests
  conformance/           IEEE model vs real execution / torch
  mutation/              mutant binaries and models
ci/                      axiom check, sorry check, statement-freeze check, full replay
```

---

## 9. Pitfalls checklist (check every kernel against it)

- [ ] FMA contraction (`-ffp-contract`, Rust never contracts by default but intrinsics may fuse)
- [ ] Reassociation from vectorised reductions, and horizontal-add order across lanes
- [ ] Loop tails and remainder handling; masked/predicated SVE lanes
- [ ] FPCR/MXCSR state: rounding mode, flush-to-zero, default NaN; who sets it (`torch.set_flush_denormal`)
- [ ] `FMAX` vs `FMAXNM` (NaN handling); `fmaxf` semantics; sign of zero
- [ ] Runtime CPU-capability dispatch picks a different variant than you verified
- [ ] `-ffast-math` or `-Ofast` anywhere in the build
- [ ] Callee contracts (SLEEF etc.) only *tested*, not proven: is that recorded in TRUSTED.md?
- [ ] Alignment assumptions, aliasing (input buffer == output buffer for in-place ops!)
- [ ] Integer index overflow for large `n`
- [ ] Toolchain drift between Lean dependencies

---

## 10. How to work

- Keep a short plan in `LOG.md` at the start of each session; record what was tried, what failed and why.
- Prefer existing tactics and automation (`vcgen`/`mvcgen` as in the chosen ISA framework, `bv_decide`, `grind`, `omega`, `norm_num`, `positivity`, interval tactics) before writing custom ones.
- When a proof fails repeatedly, first check whether the **statement or model is wrong** (run the conformance test), then whether a lemma is missing, and only then grind harder.
- Report honestly. A clear negative result ("instruction X isn't modelled", "bound only provable without subnormals") is a valid outcome.
