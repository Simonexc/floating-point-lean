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
