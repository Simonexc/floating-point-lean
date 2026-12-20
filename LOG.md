# Log

Per session: plan, what was tried, what failed and why. Per proof: wall-clock hours, approximate tokens,
agent attempts (PLAN.md rule 7).

## 2026-12-20/21 — planning and week-0 setup

- Plan: read PLAN.md; two review rounds with Fable and Astra (`reports/reviews/`); revised plan in
  `OPERATING_PLAN.md` (proof-driven development framing, `torch.sum` flagship, no owned ARM machine).
- Setup: Lean 4.36.0 + Mathlib v4.36.0 + AlphaProof Code (submodule, af5086e) build together on x86
  WSL2 (first build 2 min, 1.8 GB peak RSS with the Mathlib cache).
- Axiom audit (allowlist) verified on a negative test: rejects `sorryAx` and the generated
  `…._native.native_decide.ax_1_1` axiom.
- Found: `decide` cannot find `Decidable` for `=` on `BitVec fpFormat32.width` against a `BitVec 32`
  literal; stating results via `toNat` works.
- FADD binary32 cosim harness: model expectations for 20,729 cases (729 directed + 20,000 seeded random)
  generated in < 1 s on x86; hardware comparison runs on the GitHub ARM runner.
- Cost: not tracked for this session (setup only).

## 2026-12-21 — VM and first hardware cosim

- VM: x86-64 AMD EPYC Genoa, 64 vCPU, 251 GB RAM, 2 TB, Ubuntu 24.04. Not ARM: Lean and proof agents
  run there; ARM execution comes from GitHub `ubuntu-24.04-arm` runners (and QEMU for smoke tests).
  Clean build on the VM: 1m09s, 1.9 GB peak RSS.
- FADD binary32 cosim, 20,729 cases, result bits and FPSR[7:0]:
  - real hardware (GitHub runner, Arm Neoverse-N2, SVE): **0 mismatches** with the model.
  - QEMU 8 user-mode on the VM: 0 mismatches.
- **Finding for Phase 0:** PyTorch 2.16.0+cpu (aarch64 wheel, GCC 13.3) reports CPU capability
  `SVE128` on Neoverse-N2, not `DEFAULT`. The kernel variant that runs on current Arm servers may use SVE
  instructions rather than NEON, so the Phase-0 wheel disassembly must cover the SVE128 variant of
  `SumKernel.cpp` and check AlphaProof's SVE support (it has `SveEvalFp`).
