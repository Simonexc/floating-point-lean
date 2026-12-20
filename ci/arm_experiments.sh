#!/usr/bin/env bash
# ARM-runner experiments (called by the arm-cosim CI job with the output dir as $1).
# Keep this cheap when no experiment is pending: it runs on every push.
set -uo pipefail
OUT="${1:?output dir}"
mkdir -p "$OUT"
python3 -m pip install --quiet --index-url https://download.pytorch.org/whl/cpu torch==2.16.0 || exit 1
# Phase 0.2: dispatch / FZ probe for torch.sum.
python3 tools/wheel/dispatch_probe.py > "$OUT/dispatch_probe.json" 2> "$OUT/dispatch_probe.err"
echo "dispatch_probe exit $?" >> "$OUT/experiments_status.txt"
