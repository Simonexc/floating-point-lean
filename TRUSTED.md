# Trusted base

Everything a result depends on without proof. Each entry says what is trusted, why, and which test backs
it. Additional axioms must also be listed in `ci/approved_axioms.txt`; the CI axiom audit allows only
`propext`, `Classical.choice` and `Quot.sound` plus that list.

| # | What | Why trusted | Backed by | Status |
|---|---|---|---|---|
| T-1 | Lean 4 kernel and the pinned toolchain (`VERSIONS.md`) | Proof checker | Independent re-check with `leanchecker` / nanoda on release artifacts | planned (Phase 4) |
| T-2 | AlphaProof Code AArch64 semantics (`vendor/code-verification/arm64-semantics`, `Arm64.Trusted.*`, `AsmCore.*`) at the pinned commit | ISA model; its FP follows Arm ASL (`FPProcessNaNs`, `FPRoundBase`) with FPCR fixed to 0 (RNE, FZ=0, DN=0, AH=0) | `tests/fp_cosim`: scalar `FADD` binary32 result bits and FPSR[7:0] vs real AArch64 hardware in CI (`arm-cosim` job) | `FADD` s-form: in CI; all other instructions: not yet tested |
| T-3 | ISA extension `lean/FPLean/Trusted/ISAExt.lean`: `decodeExt`, `execExt`, `StepExt`/`StepsExt`/`StepReachesExt` for `FADD <Vd>.4S, <Vn>.4S, <Vm>.4S` and SVE `FADDA <Sdn>, <Pg>, <Sdn>, <Zm>.S` (both rejected by T-2) | Transcribes Arm ASL (`FADD (vector)`, `FADDA`) using only T-2's `fpAdd fpFormat32 .RNE`, state accessors and `orFpsr`; same `FPCR = 0` assumption as T-2. Proved conservative over T-2: `stepExt_iff_step` (equal to `Step` off the claimed words), `base_step_not_running` (on claimed words T-2 halts or faults) | `tests/fp_cosim` via `ci/arm/fp_cosim.sh`: 10^7 directed + random cases per form, full V0 (128 bits) and FPSR vs Neoverse-N2 (SVE VL = 128) | QEMU: 0 mismatches in 4·10^7; hardware: see LOG.md |

No extra axioms are approved.
