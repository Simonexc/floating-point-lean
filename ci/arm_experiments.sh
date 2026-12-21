#!/usr/bin/env bash
# ARM-runner experiments (called by the arm-cosim CI job with the output dir as $1).
# Keep this cheap when no experiment is pending: it runs on every push.
# Done: Phase 0.2 dispatch probe (tools/wheel/dispatch_probe.py), result in reports/phase0/hw/.
set -uo pipefail
OUT="${1:?output dir}"
mkdir -p "$OUT"
# Phase 0.5: torch.sum L1 conformance (reports/phase0/l1_model.md).
ci/arm/torch_sum_conformance.sh "$OUT"
echo "torch_sum_conformance exit $?" >> "$OUT/experiments_status.txt"
