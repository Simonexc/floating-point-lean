# Phase 0 item 0.1: novelty and citations

Written 2026-12-21 by a Phase 0 subagent. Sources were read on 2026-12-20 and 2026-12-21. Repos were
cloned into `.lake/work/novelty/dl/` at the commits listed below. Where only an abstract, a slide deck
or a search snippet was available, the confidence column says so.

**Question.** Has anyone published a machine-checked proof that **compiled machine code** of a real
numeric kernel (a) computes an IEEE model bit-exactly (T1) and (b) that this model meets a real-number
error bound (T2), with the two composed? Stop rule S1 fires if prior work already does binary-level
T1+T2 for real compiled kernels.

**Short answer.** No. S1 does not fire. The gap is narrower than PLAN §1 suggests, though: two works
come close, and every ingredient for a scalar version of the result is now public.

## 1. Table

Levels:
- **binary**: native machine code, as compiled.
- **asm**: assembly or IR emitted by a compiler, with the assembler and linker trusted.
- **IR**: PTX, MLIR or similar.
- **source**: C, CUDA or similar.
- **model**: a Lean or Coq model only.

T1 means the code is proved bit-exact against an IEEE model. T2 means a proved error bound against ℝ.

| Work | Level | T1 | T2 | Composed | Real compiled kernel? | Link | Confidence |
|---|---|---|---|---|---|---|---|
| **RealCake** (Becker, Rabe, Darulova, Myreen, Tatlock, Kumar, Tan, Fox; ECOOP 2022), HOL4 | **binary, by verified compilation.** CakeML compiles kernels to x86-64 or ARMv7 machine code. Its correctness theorem covers the machine code's I/O. | Yes, by construction: the CakeML compiler theorem plus ISA models with IEEE FP. L3 x86-64 was extended with a minimal FP subset; ARMv7 has FMA. | Yes. FloVer certificates give roundoff bounds against the real-number semantics of the *unoptimised* source. | **Yes, end to end:** "running the machine code … under strict IEEE-754 semantics produces a result that is within a programmer-provided error bound w.r.t. the unoptimized program evaluated under real-number semantics". | **No.** 51 FPBench straight-line kernels, 45 proved, all with the default bound 2⁻⁵. No loops: "state-of-the-art proof-producing error bound analyses only robustly support straight-line numerical kernels". Only code produced by its own verified compiler. No post-hoc verification of gcc/clang output. Double precision only. | [paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2022.1) (PDF read) | High |
| **TensorLean** (Qiang, Yang, Rong, Gu; Columbia/CertiK; arXiv 2612.05654, 2026-11-20) | **IR (PTX)** emitted by nvcc/Triton/CuTe from production kernel sources. `ptxas` and the PTX ISA are trusted. SASS is not verified. | **No bit-exact IEEE refinement found.** The semantics is real-valued PTX (`kernelReal`) plus a per-instruction round-off model (lo, hi, atol, rtol). The FP model is not validated against hardware, as far as I could see. Tensor-core rounding is a trusted assumption. | **Yes**, a forward bound against an exact ℝ tensor spec, checked against `allclose(rtol=1e-3, atol=1e-3)`. | Partly. Algebraic equality over ℝ, then a round-off step. Both are about the same PTX. | **Yes:** FlashAttention-2/3/4, DeepGEMM and Liger kernels (143 kernels, 2,078 instances). For FlashAttention, 67 of 246 instances satisfy all four properties. Verified one compiled instance at a time. SMT (z3/cvc5) discharges obligations; the soundness theory is in Lean. Code "will soon" be released. | [tensorlean.ai](https://tensorlean.ai), [arXiv](https://arxiv.org/abs/2612.05654), [slides](https://www.cs.columbia.edu/~gxyang/slides/tensorlean/) | Medium. Read the slides and about 100k characters of the HTML paper, not the whole paper. Per-kernel FP-bound coverage is unclear. |
| **John Harrison, Intel IA-64 libm/division** (HOL Light, about 1999–2003) | **asm.** Hand-written Itanium instruction sequences, modelled in HOL Light. | Partly. The sequences are modelled with IEEE ops and FMA; it is not a decoded binary. | Yes: ulp and relative error bounds for division, square root, exp and trigonometric functions. | Yes, at the algorithm and instruction-sequence level. | Shipped Intel library code, but hand-written assembly algorithms, not compiler output, and not post-hoc on a binary with an ISA decoder. | [tang.pdf](https://www.cl.cam.ac.uk/~jrh13/papers/tang.pdf), [slides](https://www.cl.cam.ac.uk/~jrh13/slides/scan-28sep10/slides.pdf) | Medium. Search snippets plus my background knowledge; the papers were not re-read. |
| **LAProof / VCFloat2 / VST** (Kellison, Appel, Tekriwal, Bindel; ARITH 2023; Appel 2025 COO→CSR) | **source** (C, via VST). It can reach CompCert assembly through CompCert's theorem. | Source C is proved against Flocq IEEE semantics. | Yes: backward and mixed bounds for dot products and CSR sparse matrix-vector multiply; Jacobi; ODE leapfrog. | Yes at source level. I did **not** verify that the CompCert composition was actually carried out down to asm in these papers. | C written for verification, not library or production binaries. | [LAProof](https://collaborate.princeton.edu/en/publications/laproof-a-library-of-formal-proofs-of-accuracy-and-correctness-fo/), [COO-CSR](https://www.cs.princeton.edu/~appel/papers/coo-csr.pdf) | Medium-high on the level; low on whether the composition reached asm |
| **lean-hardware-float** (Kim Morrison, Lean FRO; blog 2026-12-14; repo HEAD c992de6, 2026-12-20) | model of ISA instructions. Not a program verifier. | Specifies bit-exact **scalar** results: x86-64 SSE/SSE2/FMA3 with MXCSR, x87 with its control word, and **A64 scalar with FPCR/FPSR**. Flags, NaN payloads and traps are included. Vector/NEON and SVE are explicitly **out of scope** (its PLAN.md line 257). Validated by about 1.5·10⁹ checks on Graviton4, about 4·10⁸ on EPYC, and TestFloat. | Only single-operation rounding bounds over `Rat` (`IEEEFloat/Theory/ErrorBounds.lean`: `round_error_le_half_ulp`, `round_error_normal_nearest`, …). No summation or kernel bounds. Lean core and Std only; no Mathlib or ℝ. | n/a | No. "Consumer sequences" (`X86Float/Consumer/`) prove short compiler idioms (u64→double, fmin/fmax) exactly equal to the spec. Those are exact T1 results for 2–5 instruction idioms, not accuracy proofs. | [repo](https://github.com/kim-em/lean-hardware-float), [blog](https://kim-em.github.io/blog/2026-12-14-floating-point-bit-for-bit/) | High (repo read). Toolchain **v4.38.0-rc2**; STATUS.md says it also builds on v4.37.1. No `implemented_by`/`extern`; it audits itself for both. |
| **kim-em/lean-verified-c-compiler + lean-verified-asm** (Lean FRO) | **binary, by verified compilation** (C to x86-64, in progress, milestone 3). AArch64 is integer-only in the asm library. | Planned: every `float`/`double` op is lean-hardware-float's C view, "preserved exactly". | No. | No. | No. | [compiler](https://github.com/kim-em/lean-verified-c-compiler), [asm](https://github.com/kim-em/lean-verified-asm) | High on current state. **Scoop vector:** this compiler plus FloatLib would be a Lean RealCake. |
| **AlphaProof Code** (google-deepmind/code-verification) | binary (AArch64 ELF, libsignal) | ISA model has scalar FP (per our reviews). The FP/SIMD register file is modelled. Ordinary vector FADD is rejected by the SIMD evaluator (Astra round 2; not re-checked here). | **None.** Case studies are cryptographic; the only "bound" is an attacker-advantage bound. | No. | No FP kernel. | [site](https://google-deepmind.github.io/code-verification/) | High on "no FP accuracy". I read the first 100k of 285k characters of the site. FPCR was not mentioned in the part read. |
| **Kraken** (AeneasVerif) | asm (x86-64, AArch64) | x64 SSE uses Lean core `Float32` with NaN patching (`Kraken/X64/Semantics.lean:194-209`). No AArch64 FP. | No. The FFmpeg `ff_scalarproduct_float` example proves memory safety only. | No. | FFmpeg routine, memory safety only. | [repo](https://github.com/AeneasVerif/kraken) | High |
| **Tacit Research**, "proved faster machine code" | binary (Arm64), equivalence of a rewrite to the original | Integer equivalence | No FP mentioned. | — | libsignal field arithmetic | [blog](https://tacitresearch.com/blog/proved-faster-machine-code/) | High |
| **LNSym** (leanprover/LNSym) | binary (AArch64) | No FP arithmetic, no FPCR (Fable round 1). Not re-checked. | No | — | Crypto | [repo](https://github.com/leanprover/LNSym) | Medium (relayed) |
| **"Proving LLM-Generated GPU Kernels Correct and Safe"** (Browne, Lee, Salvi; arXiv 2610.24548; NeurIPS 2026) | **source** (CUDA AST via clang, then Velvet) | Exact equivalence with a spec in the same operation order ("summation order is part of the specification"). Transcendentals opaque. | **No** error bounds. | — | 30 KernelBench problems, as generated kernels | [arXiv](https://arxiv.org/abs/2610.24548) | High (HTML read) |
| **KCert** (UT InfraAI blog, 2026-12-14), Rocq | IR (MLIR `scf`), verified passes. LLVM and `ptxas` trusted. | Bit-exact passes. | An error bound relative to the *original FP reference kernel* (Flocq), not to ℝ. | Per pass. | KernelBench (217/248 within 10⁻² in TF32) | [blog](https://ut-infraai.github.io/2026/12/14/kcert-verified-gpu-compiler/) | Medium (blog only) |
| **"Formalizing PTX in Lean"** (Koska ×3; arXiv 2611.04447) | IR (PTX), simple hand implementations | FP modelling not stated in the abstract | Not stated | — | "Simple implementations" of GEMM, FlashAttention, MoE | [arXiv](https://arxiv.org/abs/2611.04447) | Low (abstract only) |
| **VeriTile** (arXiv 2612.23724, 2026-12-15) | source/IR (Triton) | FP equivalence modulo rewrite rules, some only statistically validated | No | — | Triton kernels | [alphaxiv](https://alphaxiv.org/abs/2612.23724) | Low (search snippet only) |
| **"Machine-Checked Triple Correctness of Scientific Simulations"** (arXiv 2612.27284) | model (Lean checkers in exact ℚ; "a proof about the function that is compiled, not a verified compilation") | No | Exact arithmetic. The one FP piece is Frama-C/WP on C source. | — | DFT checker, not the solvers | [arXiv](https://arxiv.org/abs/2612.27284) | Medium |
| **FloatLib** (lean-dojo; arXiv 2609.19352; HEAD 734ff6d, 2026-12-19) | model (executable Lean) | Refinement of executable Lean kernels to the spec. Says explicitly that no theorem covers Lean's compiler or the hardware (TRUST.md). | Yes: standard model with gradual underflow, mixed error, **reduction-tree depth and weight bounds** (see §3). | Within Lean only. | No compiled code | [repo](https://github.com/lean-dojo/FloatLib), [arXiv](https://arxiv.org/abs/2609.19352) | High (repo read) |
| **TorchLean** (arXiv 2602.22631) | model (Lean tensors, binary32 kernel). ATen/CUDA only behind FFI. | No | Bound propagation and certificate checking on models; no FP accuracy theorem about compiled ATen found. | — | No | [arXiv](https://arxiv.org/abs/2602.22631) | Medium (abstract only) |
| **FLoPS** (P3109, arXiv 2602.15965), **FloatSpec**, **Flean**, **fp-lean** | model | — | Some per-op or RMS bounds | — | No | per PLAN §3.1 | Medium (snippets plus reviews) |
| **FloVer / Dandelion** (Becker et al., Coq+HOL4) | source expressions; checker binaries extracted through CakeML | — | Yes, straight-line | — | No | [arXiv 1707.02115](https://arxiv.org/abs/1707.02115) | High |
| **CompCert FP** (Boldo, Jourdan, Leroy, Melquiond 2015) | asm (verified compilation) | Preserves IEEE semantics | No bounds by itself. Paired with Frama-C source proofs in Boldo et al.'s wave-equation work. | Source bound plus compiler preservation | No | — | Medium (background knowledge, not re-read) |
| **ACL2 x86isa** | binary (x86) | SSE FP instructions are specified, with MXCSR | No numerical proofs found | — | No | [manual](https://www.cs.utexas.edu/users/moore/acl2/manuals/current/manual/index-seo.php/X86ISA____INTRODUCTION) | Medium |
| **Zellic + V12**, x86 glibc binary (2026) | binary | — | No. Security property only. | — | Process, no FP | [blog](https://www.zellic.io/blog/x86-formal-verification-intro/) | Low (snippet) |
| **Hallman–Ipsen** (arXiv 2203.15928; I believe Numer. Math. 2023, not checked) | paper mathematics | — | Deterministic and probabilistic summation bounds on computational trees. Not mechanised. | — | — | [arXiv](https://arxiv.org/abs/2203.15928) | High on existence. Whether the bound is stated in terms of tree height is not checked from the abstract. Higham's *Accuracy and Stability* (2002), eq. 4.4/Lemma 3.1, already gives the depth bound. |

**Not found, searched:**
- Lean Zulip (web search plus the `#general` archive index): no thread on binary-level FP accuracy. The Zulip archive was **not searched exhaustively**.
- arXiv 2025–2026 (several queries).
- Leo de Moura's 2026 slide titles: none mention floating point. Slide contents were not opened.
- Isabelle x86 FP: nothing found beyond the AFP IEEE library and a UTwente MSc thesis on source-level ulp bounds.
- Verification of SLEEF, glibc or CORE-MATH machine code: SLEEF uses randomized testing.
- arXiv 2609.37844 and 2611.21570 surfaced but were not read.

## 2. Verdict on S1

**S1 does not fire.** No work found does T1+T2 composed, post hoc, on native machine code produced by
an ordinary compiler (gcc/clang/nvcc+ptxas) for a real kernel. The nearest works each miss one axis:
- **RealCake** has binary-level T1+T2 composed, but only through its own verified compiler, for
  straight-line FPBench expressions, with no loops and no third-party binaries.
- **TensorLean** has T2 on real compiled kernels, but at PTX level (an IR; `ptxas` trusted), with a
  real-valued semantics plus a per-op round-off model rather than a hardware-validated bit-exact IEEE
  refinement, SMT in the trusted base, and per-instance (fixed-configuration) verification.
- **Harrison** has asm-level T1+T2 for shipped Itanium libm code, but hand-written, not compiler
  output, and not proved against a decoded binary.

PLAN §1's sentence "Nobody has published this combination" is **too broad as written**. RealCake and
Harrison already have machine-code-level FP accuracy proofs, and TensorLean has accuracy proofs for
compiled production kernels. The claim must be narrowed as below.

**Scoop risk: high, and concentrated in the Lean ecosystem.** lean-hardware-float (scalar A64 + FPCR,
x86 SSE + MXCSR) with Kraken or AlphaProof Code, plus FloatLib's depth theorem, gives anyone the
ingredients for scalar binary T1+T2 in weeks. Lean FRO's verified C compiler would yield a Lean
RealCake. None of these give vector (NEON) FP semantics, which is out of scope for
lean-hardware-float and rejected by AlphaProof's evaluator. **Since 2026-12-17 Rattle does** (proved
AVX2/AVX-512 floating-point assembly on x86-64, through its own compiler and type theory; see the
Rattle section below): vector FP at machine level is no longer a gap by itself. What remains
distinctive is post-hoc verification of an unmodified third-party binary, on AArch64 with SVE.

## 3. FloatLib facts needed for the T2 lemma

Repo state:
- `lean-dojo/FloatLib` HEAD `734ff6d`, toolchain `leanprover/lean4:v4.37.0`. Ours is v4.36.0, so there
  is a toolchain conflict; lean-hardware-float is on v4.38.0-rc2.
- `implemented_by`: there is exactly one in the library, the posit decoder
  (`Posit/Model/Decode.lean:152`, with an equality proof). No `@[extern]`.
- Neither attribute appears in the reduction files below. `native_decide` appears only in tests
  (47 sites, per TRUST.md).
- The binary-interchange `Model.add` path is pure Lean.

Theorems that serve the target lemma "|ŝ − s| ≤ γ_h Σ|xᵢ| for a summation tree of depth h, with
gradual underflow":

1. `FloatLib.Floats.Formats.BinaryInterchange.Model.ReductionTree.abs_toReal_eval_sub_sum_le_depth`
   (`FloatLib/Floats/Formats/BinaryInterchange/Reduction/Tree.lean:135`):
   ```lean
   (t : Numerics.ReductionTree (Model fmt)) (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
   |toReal (t.eval add id) - (t.leaves.map toReal).sum| ≤
     ((1 + unitRoundoffAt fmt) ^ t.depth - 1) * t.sumAbs toReal
   ```
   It holds for round-to-nearest-even with gradual underflow and has **no normal-range hypothesis**.
   It rests on `allNodes_abs_toReal_add_sub_le`, which in turn rests on
   `abs_toReal_add_sub_le_unitRoundoffAt`: a sum of two grid points has no underflow term.
2. `...Model.ReductionTree.abs_toReal_eval_sub_sum_le_depth_mode` (line 254): the same bound for any
   rounding attribute, under `InRange mode t`.
3. Discharging `FiniteEval`:
   - `...ReductionTree.InRange.finiteEval` (line 220);
   - `...ReductionTree.inRange_of_weight_le` (line 268): finite leaves and a weight at most
     `posMaxFinite` give `InRange`.
4. Per-input depth, which is sharper and useful for the cascade's uneven depths:
   `...Model.ReductionTree.abs_toReal_eval_sub_sum_le_weight` (line 172), together with
   `FloatLib.Numerics.ReductionTree.weight` and `weight_le_pow_depth`.
5. Generic, for any `combine` (so it could apply directly to AlphaProof's `fpAdd32` or to
   lean-hardware-float's add, given only a local relative-error premise):
   `FloatLib.Numerics.ReductionTree.abs_eval_sub_exact_le_depth` (`Numerics/Reduction/Error.lean:341`).
6. Tree plumbing in `FloatLib.Numerics.ReductionTree`: `depth`, `clog_le_depth`,
   `depth_le_nodeCount`, `eval_add_eq_sum`. Also `Model.reduceInOrder_eq_reduceAlong` and
   `Model.abs_toReal_reduceAlong_sub_le_depth` for loops.
7. **Missing, and our own lemma to write:** the bridge `(1+u)^h − 1 ≤ h·u/(1 − h·u)` for `h·u < 1`
   (Higham Lemma 3.1), which turns the result into γ_h form. No such lemma was found in FloatLib by
   grep. It is about 20 lines of Mathlib. Alternatively, state the contract with `(1+u)^h − 1`
   directly, which is sharper.

## 4. Defensible novelty claim

> We give, to our knowledge, the first machine-checked proof, checked by Lean's kernel with no SMT in
> the trusted base, that an **unmodified shipped binary produced by a conventional optimising compiler**
> (the AArch64 `vectorized_inner_sum` code in a pinned PyTorch wheel) meets a **real-number accuracy
> contract for all input lengths n**. This is obtained by composing (T1) a proof that the decoded
> machine code, NEON vector loop and tails included, computes bit-for-bit a Lean IEEE-754 summation
> model under default FPCR, with (T2) a reduction-tree bound |ŝ − s| ≤ ((1+u)^D − 1)·Σ|xᵢ| whose
> depth D = O(n^¼) we derive for PyTorch's cascade. Prior work either reaches machine code only through
> its own verified compiler, either for straight-line kernels (RealCake) or, since 2026-12-17, for
whole programs with loops, SIMD and per-operation IEEE error bounds on x86-64 (Rattle), proves accuracy at the IR level
> under a per-operation round-off model with `ptxas` and SMT trusted and per fixed instance
> (TensorLean), handles hand-written instruction sequences (Harrison's IA-64 work), or proves
> bit-exact FP semantics or accuracy without connecting the two (lean-hardware-float, AlphaProof Code,
> FloatLib, LAProof). We further measure the cost of re-establishing the proof after real source and
> compiler changes.

Every qualifier in that claim is load-bearing:
- "conventional compiler / post hoc"
- "shipped binary"
- "vector loop, all n"
- "kernel-checked, no SMT"
- "composed"

If the NEON loop or the wheel binary is dropped, the claim collapses to a near-RealCake or
near-Harrison result in Lean. Since Rattle, "composed T1+T2" and "vector FP at machine level" are not
distinctive on their own; the load-bearing qualifiers are "unmodified shipped binary from a
conventional compiler, post hoc" and "AArch64 with SVE". That would still be publishable, but it would not be first-of-kind.

## 5. Items not verified

- TensorLean: whether any T1-like bit-exact IEEE layer exists, the full trusted base, and per-kernel
  FP-bound coverage. Only part of the paper and the slides were read; the code is not yet public.
  **Re-check before writing the paper.**
- RealCake: the precise FP coverage of the ARMv7 model, as stated in the paper but not checked in
  code.
- LAProof/VST: whether an actual CompCert composition to asm was carried out.
- Harrison: details were taken from search snippets and memory, not re-read.
- AlphaProof Code: FPCR modelling. Only 100k of 285k characters of the site were read; the reviews
  say it has scalar FP and rejects vector FADD.
- The Lean Zulip was not exhaustively searched.
- Leo de Moura's slide contents, Hallman–Ipsen's journal version, VeriTile, arXiv 2611.04447,
  2609.37844 and 2611.21570 were seen at abstract or snippet level only, or not read.

## Rattle (released 2026-12-17)

Added 2026-12-21. Source: `github.com/anthropics/rattle`, branch `main`, commit `3237c14`
(2026-12-17). I read the five docs below in full, plus `rattle/examples/rounding/README.md` and the
first 60 lines of `rattle/examples/ray_tracer/lemmas/specs/Near.antt`. I did not read proofs, the
x86 model's Lean code, `THREAT_MODEL_DETAILS.md` or `x86-user/docs/CLAIM.md`. All paths below are in
that repo. The ray tracer's README is at `rattle/examples/ray_tracer/README.md`. The other four paths
existed as given.

### What it is

- **Language.** "Rattle is a Rust-like, dependently-typed language". Functions carry `requires` and
  `ensures` contracts written in AnTT (`README.md`).
- **Proof assistant.** AnTT is "the dependent type theory and proof assistant in which contracts and
  proofs are written". It implements Cartesian cubical type theory. Mathlib has been translated into
  it: "over 230,000 theorems, translated and checked" (`README.md`).
- **Level reached.** The goal is verification "all the way down to their executable's bytes running
  on the target processor". Proofs are about MIR. "The compiler then lowers MIR into an x86 Linux
  executable via its verified backends, and each backend has to prove that it preserves the original
  program's semantics." Source-to-MIR lowering is trusted (`README.md`). So the theorem reaches
  x86-64 machine code, through Rattle's own verified compiler. It also has "a fully verified,
  self-hosted O3 backend" (`README.md`).
- **Target.** "We currently only support x86-64 Linux with no glibc" (`README.md`, Open questions).
  The threat model assumes "an x86-64-v3 processor that our model covers and a kernel that behaves
  as Linux 6.18 intends" (`rattle/docs/THREAT_MODEL.md`).
- **Guarantee.** Given a correct trusted base, every run of a verified executable "has no undefined
  behavior, for any input and any thread schedule" and "meets `main`'s contract". Termination is
  also covered under conditions. No claims about time, memory use or side channels
  (`rattle/docs/THREAT_MODEL.md`).
- **x86 model.** A model of x86 processors and Linux processes, "in both Lean and AnTT"
  (`x86-model/README.md`). Its Lean version is executable. It runs GCC, Python, Java and Doom, and
  boots Linux (`README.md`). "That real systems behave as the model says is tested, not proved"
  (`x86-model/README.md`). The claim covers Intel from Haswell and AMD from Zen
  (`x86-model/x86/docs/CLAIM.md`, Scope).
- **Ray tracer.** Two theorems (`rattle/examples/ray_tracer/README.md`):
  1. `SpecConverges`: a real-number, non-deterministic path tracer (about 170 lines of AnTT)
     converges to the rendering equation, assuming excluded middle and a non-degenerate scene.
  2. Each implementation refines that specification:
     `ensures { result ∈ picture (3 ÷ 100_000) net scene.now }`. The image is a member of a set of
     acceptable images, not one fixed image.
- **IEEE 754 in the ray tracer.** "Our proof bounds the IEEE 754 rounding error of each operation and
  then shows that the accumulated error stays within the tolerance" (ray tracer README).
  `lemmas/specs/Near.antt` defines `Near size error a x`: float `a` is finite and within `error` of
  real `x`. Per-op error is `ulp f = bit (prec f) * 9/8`, "which covers underflow". The tolerance ε
  is geometric (3·10⁻⁵ for `fast`, 10⁻⁹ for `plain`, on coordinates in [−1, 1]). The README says the
  theorems "do not bound the error of an individual image". A per-pixel bias bound at fixed ε exists,
  but "we have only proven that it is small for one test scene".
- **AVX2 / AVX-512.** `fast` uses 8-wide AVX2 throughout. A "hand-written AVX2 and FMA kernel" in
  inline assembly traverses the BVH, and an AVX-512 version is "verified" too. The AVX-512 build
  "assumes, without checking, a processor with VBMI2, VNNI and VPOPCNTDQ" (ray tracer README). The
  zlib demo also has proved inline AVX-512 assembly (`README.md`).
- **Correctly rounded f32 functions.** Seventeen functions "are proved to return the `f32` nearest to
  the real value, for every argument", and `sin`, `cos`, `tan` for angles up to 6.5
  (`rattle/examples/rounding/README.md`).
- **Trusted base** (`rattle/docs/THREAT_MODEL.md`): AnTT's kernel, elaborator and cache ("no person
  has read the kernel line by line"); the front end (source to MIR); the semantics of MIR, the
  program logic and theorem statements; the x86 and Linux models, "tested (often on an emulated
  processor) but not proven to match real systems"; the driver; the `rattle` executable, its
  bootstrap and the AnTT and musl it links; Bazel and SHA-256. Foreign functions' contracts become
  axioms. Known holes are listed (stale AnTT caches, custom axioms, misleading contracts). The
  x86 claim lists 49 numbered hardware assumptions, A1 to A49 (`x86-model/x86/docs/CLAIM.md`).

### What we aim to do that it does not (our side is a target: our binary T1 is not yet proved)

| # | Candidate difference | Verdict | Evidence or reason |
|---|---|---|---|
| a | We target an existing GCC-built production binary (the torch wheel), not output of our own compiler; its T1 is stated, not yet proved (Phase 2). | **Confirmed** for what the docs show. | Rattle's theorems cover executables built by its own compiler: "Rattle makes no guarantees for a program that's built without proofs". For C code: "Calls to C take their declared contract as an axiom, and no theorem covers the resulting executable" (`README.md`). The x86 model *runs* GCC-built binaries, but running is testing, not proof. Caveat: the model has a Lean version, and `x86-demo` proves the binaries that a small compiler emits correct against it (`x86-model/README.md`). Nothing stops someone from using it on a third-party binary, but no doc shows that done. |
| b | AArch64 with SVE, not x86-64. | **Confirmed.** | "We currently only support x86-64 Linux with no glibc" (`README.md`). The processor model is x86 only (`x86-model/README.md`). No Arm, NEON or SVE in any doc read. |
| c | Bit-exact per-binary result spec (T1) plus a real error bound (T2). | **Partly.** | The ray tracer does not give a bit-exact result. Its contract is membership in a set of images, with a geometric tolerance and "each output byte may be rounded in either direction". It has no error bound on one image, only convergence in the limit and a bias bound shown small for one scene (ray tracer README). So for the ray tracer, both T1 and a T2-style numeric bound are absent. The rounding example is tied to ℝ: the result is "the `f32` nearest to the real value" (`rattle/examples/rounding/README.md`), bit-exact for non-NaN results. It is **not** bit-exact for NaN: its `Nearest` is defined with `Gives` ([`specs/Lib.antt` L17–19 at `3237c14`](https://github.com/anthropics/rattle/blob/3237c14/rattle/examples/rounding/specs/Lib.antt#L17-L19)), whose NaN case only requires *a* NaN, not a payload ([`Numbers/Elementary.antt` L43–51](https://github.com/anthropics/rattle/blob/3237c14/rattle/library/core/specs/Numbers/Elementary.antt#L43-L51)). Still a T1+T2-style pair for scalar functions, through its own compiler, and it is a **result**. Ours is a **target**: our flagship binary T1 (`VisT1V2_*`) is stated, not proved (Phase 2); what we have proved is T2 at the model level, the model-level contract, and T1 for spike code. Our remaining difference is the binary (a), the vector reduction and exact NaN payloads in the statement, not the T1+T2 shape, and only once our T1 is proved. |
| d | Hardware co-simulation of the trusted ISA extension on the target CPUs. | **Not a difference.** | Rattle also tests its machine model on hardware: "large amounts of fuzz testing on real hardware" (`x86-model/README.md`), with a detailed per-claim test record (`x86-model/x86/docs/CLAIM.md`). Its testing is far larger than ours. |
| e | Proof checked by an established kernel (Lean 4). | **Confirmed**, but a weak point. | Rattle uses AnTT, whose "kernel and elaborator are new, and no person has read the kernel line by line" (`rattle/docs/THREAT_MODEL.md`). Note that the x86 model also exists in Lean. |

### What it does that we do not

- **A verified optimising compiler.** "A fully verified, self-hosted O3 backend that is competitive
  with LLVM O3" (`README.md`). We trust nothing about GCC, but we also target only one function, and have not yet proved it.
- **Whole programs.** Absence of undefined behaviour for any input and thread schedule, data-race and
  deadlock freedom, termination, a Linux process model with system calls
  (`rattle/docs/THREAT_MODEL.md`, ray tracer README). We target one leaf kernel (binary proof not yet done). Qualification: its
  termination is conditional: a verified build "terminates if `main` is total, no thread is starved,
  and Linux answers the runtime's calls", a program may still abort by running out of stack, heap or
  threads (a stack overflow satisfies any contract), and there are no claims about time or memory
  ([`THREAT_MODEL.md` L9–17 at `3237c14`](https://github.com/anthropics/rattle/blob/3237c14/rattle/docs/THREAT_MODEL.md#L9-L17)).
  The ray tracer's termination is conditional too: "`render` is additionally proven to terminate (if
  its caller holds no locks) and to never panic" (its code states `total_if { 100 < this-call.lock_limit }`)
  ([ray tracer README L208–210](https://github.com/anthropics/rattle/blob/3237c14/rattle/examples/ray_tracer/README.md#L208-L210)).
  Separately, its *convergence* theorem (`SpecConverges`) holds only for "ordinary" scenes (every
  surface absorbs some light, shapes sharing an exposed face share a material, the camera is outside
  every shape, non-zero view and sun area); those conditions concern convergence, not termination.
  (Checked against the files at `3237c14` in rounds 3 and 4.)
- **A much larger hardware model.** Full x86 with paging, interrupts, virtual machines and memory
  order; it boots Linux (`x86-model/README.md`). Our ISA extension adds two instructions to an
  existing AArch64 semantics.
- **Hand-written vector assembly, proved.** AVX2, FMA and AVX-512 inline assembly (ray tracer
  README). This is vector floating point at machine level, which §2 above names as the gap that no
  other work fills. It is x86, not Arm.
- **Specification checked against physics.** Convergence to the rendering equation, plus theorems
  about the specification itself (ray tracer README).
- **Correctly rounded libm** for 17 `f32` functions (`rattle/examples/rounding/README.md`).

### Effect on §2 and §4

S1 still does not fire. Rattle, like RealCake, reaches machine code only through its own verified
compiler. But it removes RealCake's limits: it has loops, SIMD, threads, hand-written AVX assembly
and floating point with per-operation IEEE error bounds. §2 and §4 above were updated accordingly (round 2). Our claim
rests on (a), the unmodified GCC-built wheel, and (b), AArch64 vector and SVE code. "Composed T1+T2"
alone is no longer distinctive. Scoop risk rises: the Lean x86 model, which has its own decoder, could be
used on a third-party x86 binary, though Rattle's docs show no such use.
