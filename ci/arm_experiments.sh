#!/usr/bin/env bash
# ARM-runner experiments (called by the arm-cosim CI job with the output dir as $1).
# Keep this cheap when no experiment is pending: it runs on every push.
# Done: Phase 0.2 dispatch probe (tools/wheel/dispatch_probe.py) -> reports/phase0/hw/;
#       Phase 0.5 conformance (ci/arm/torch_sum_conformance.sh) -> reports/phase0/hw/conformance/.
set -uo pipefail
OUT="${1:?output dir}"
mkdir -p "$OUT"
# Phase 1.2: generalised FP cosim (scalar FADD, vector FADD .4S, FADDA, FADDP), 10^7 cases per form.
# Kept as a standing regression gate (about 1 min).
ci/arm/fp_cosim.sh "$OUT"; echo "fp_cosim exit $?" >> "$OUT/experiments_status.txt"
# Data-path program cosim (lane moves, Q loads/stores, whilelo+NZCV, ld1w, the SVE128 tail loop).
ci/arm/prog_cosim.sh "$OUT"; echo "prog_cosim exit $?" >> "$OUT/experiments_status.txt"
# Done (one-off): level_power=5 conformance: GEN_EXTRA=--lp5-only GEN_TAG=_lp5 ci/arm/torch_sum_conformance.sh
