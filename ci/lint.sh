#!/usr/bin/env bash
# Cheap source lint; the authoritative check is the axiom audit. Fails on escape hatches in our Lean sources.
set -euo pipefail
cd "$(dirname "$0")/.."
pat='\b(sorry|admit|native_decide|implemented_by|extern)\b|decide \+native|bv_decide'
if grep -rnE "$pat" lean/ --include='*.lean' | grep -v '^\s*--'; then
  echo "lint: forbidden construct found (see above)"; exit 1
fi
echo "lint: ok"
