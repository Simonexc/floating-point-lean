# Trusted base

Everything a result depends on without proof. Each entry says what is trusted, why, and which test backs
it. Additional axioms must also be listed in `ci/approved_axioms.txt`; the CI axiom audit allows only
`propext`, `Classical.choice` and `Quot.sound` plus that list.

| # | What | Why trusted | Backed by | Status |
|---|---|---|---|---|
| T-1 | Lean 4 kernel and the pinned toolchain (`VERSIONS.md`) | Proof checker | Independent re-check with `leanchecker` / nanoda on release artifacts | planned (Phase 4) |
| T-2 | AlphaProof Code AArch64 semantics (`vendor/code-verification/arm64-semantics`, `Arm64.Trusted.*`, `AsmCore.*`) at the pinned commit | ISA model; its FP follows Arm ASL (`FPProcessNaNs`, `FPRoundBase`) with FPCR fixed to 0 (RNE, FZ=0, DN=0, AH=0) | `tests/fp_cosim`: scalar `FADD` binary32 result bits and FPSR[7:0] vs real AArch64 hardware in CI (`arm-cosim` job) | `FADD` s-form: in CI; all other instructions: not yet tested |

No extra axioms are approved.
