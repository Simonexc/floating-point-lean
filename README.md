# floating-point-lean

Lean 4 proofs that compiled AArch64 floating-point kernels are correct: bit-exact refinement of an
IEEE-754 schedule model (T1) and a proven error bound against a real-valued specification (T2). The
flagship target is PyTorch's CPU `torch.sum` (float32). The longer-term aim is proof-driven development:
proofs as a CI gate that survives code and compiler changes.

- `PLAN.md`: original research plan and rules.
- `OPERATING_PLAN.md`: how it is executed (revised after review; see `reports/reviews/`).
- `TRUSTED.md`, `VERSIONS.md`, `LOG.md`: trusted base, pinned versions, work log.

## Build

```bash
git submodule update --init
lake exe cache get
lake build            # includes the axiom audit (AxiomAuditBuild)
rm -rf .lake/build/lib/lean/AxiomAuditBuild*; lake build AxiomAuditBuild   # force a fresh audit
ci/lint.sh
```

The AArch64 cosim (`tests/fp_cosim/`) runs on real Arm hardware in CI (`.github/workflows/ci.yml`).

## Licence of vendored code

`vendor/code-verification` is Google DeepMind's AlphaProof Code (Apache-2.0), used unmodified as the
AArch64 ISA model.
