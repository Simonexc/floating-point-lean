#!/usr/bin/env bash
# Cheap source lint; the authoritative check is the axiom audit (ci/AxiomAuditLib.lean).
# Fails on escape hatches and on `axiom` declarations in our Lean sources (lean/).
set -euo pipefail
cd "$(dirname "$0")/.."
pat='\b(sorry|admit|native_decide|implemented_by|extern)\b|decide \+native|bv_decide'
# Lines whose code part (before any `--`) matches; full-line comments are ignored.
hits=$(grep -rnE "$pat" lean/ --include='*.lean' | grep -vE '^[^:]+:[0-9]+:\s*--' || true)
if [ -n "$hits" ]; then echo "$hits"; echo "lint: forbidden construct found (see above)"; exit 1; fi
ax='^\s*(@\[[^]]*\]\s*)?((private|protected|noncomputable|unsafe|partial)\s+)*axiom\s+[^[:space:]]+[^:]*:'
hits=$(grep -rnE "$ax" lean/ --include='*.lean' || true)
if [ -n "$hits" ]; then echo "$hits"; echo "lint: axiom declaration found (see above)"; exit 1; fi
echo "lint: ok"
