# floating-point-lean

Lean 4 proofs that compiled AArch64 floating-point kernels are correct: bit-exact refinement of an
IEEE-754 schedule model (T1) and a proven error bound against a real-valued specification (T2). The
flagship target is PyTorch's CPU `torch.sum` (float32). The longer-term aim is proof-driven development:
proofs as a CI gate that survives code and compiler changes.

- `PLAN.md`: original research plan and rules.
- `OPERATING_PLAN.md`: how it is executed (revised after review; see `reports/reviews/`).
- `TRUSTED.md`, `VERSIONS.md`, `LOG.md`: trusted base, pinned versions, work log.

## Status and claim qualifiers

Checkpoint 1 is decided (`reports/decisions/2026-12-22-checkpoint1.md`): the model-level contract v2.2,
the frozen budget `refDepthD`, the bridge, T2, the schedule model, skeleton v2 and the trusted
definitions T-3/T-8 are **approved** (`ci/approved_statements.txt`, compared in CI with the
owner-controlled ref `approved/cp2`). Checkpoint 2 (`reports/decisions/2026-12-22-checkpoint2.md`)
approved one binary-level statement, `VisT1V2_SVE128`. It is **proved** for the pinned wheel's bytes
(`visT1V2_SVE128_pinned`); two independent reviews confirmed the proof with caveats and no blocker
(`reports/reviews/2026-12-22-astra-phase2.md`, `reports/reviews/2026-12-22-fable-phase2.md`). The other
binary-level statements are still **proposed**, not approved. That includes the binary contract v2.2, although
it is also proved for the same bytes (`visContractV2_2_SVE128_pinned`). Every binary-level result carries the standard qualifiers in
[`TRUSTED.md`, "Claim qualifiers"](TRUSTED.md#claim-qualifiers): the judgment gives the eventual
outcome, not first return; execution confinement is not stated; that an actual `ret` ran is not proved.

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
