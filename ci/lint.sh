#!/usr/bin/env bash
# Cheap source lint; the authoritative check is the axiom audit (ci/AxiomAuditLib.lean).
# Fails on escape hatches (including a direct `sorryAx`) and on `axiom` declarations in our Lean
# sources: lean/, tests/**/*.lean and ci/*.lean. Not ci/audit_fixtures/, whose files contain these on
# purpose (each must fail the audit).
set -euo pipefail
cd "$(dirname "$0")/.."
srcs=(lean/ tests/ ci/*.lean); [ $# -gt 0 ] && srcs=("$@")   # args: other paths (used by ci/gate_fixtures)
pat='\b(sorry|sorryAx|admit|native_decide|implemented_by|extern)\b|decide \+native|bv_decide'
# Lines whose code part (before any `--`) matches; full-line comments are ignored.
hits=$(grep -rnHE "$pat" "${srcs[@]}" --include='*.lean' | grep -vE '^[^:]+:[0-9]+:\s*--' || true)
if [ -n "$hits" ]; then echo "$hits"; echo "lint: forbidden construct found (see above)"; exit 1; fi
# `axiom NAME` followed by a binder or a colon, anywhere on a code line (also after `... in`, which
# the earlier line-start pattern missed: `set_option x y in axiom foo : False`).
ax="(^|[[:space:]])axiom[[:space:]]+[A-Za-z_][A-Za-z0-9_.'!?]*[[:space:]]*(\\{|\\(|\\[|:)"
hits=$(grep -rnHE "$ax" "${srcs[@]}" --include='*.lean' | grep -vE '^[^:]+:[0-9]+:\s*--' || true)
if [ -n "$hits" ]; then echo "$hits"; echo "lint: axiom declaration found (see above)"; exit 1; fi
echo "lint: ok"
