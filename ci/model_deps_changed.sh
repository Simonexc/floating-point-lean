#!/usr/bin/env bash
# Decides whether CI must run the FULL model-binding regeneration (ci/check_model_binding.sh --full):
# prints "true" if any model dependency or committed expectation changed between BASE and HEAD, or if
# BASE is missing, all zeros or not in the history (fail closed); "false" otherwise.
# Usage: ci/model_deps_changed.sh BASE
set -uo pipefail
cd "$(dirname "$0")/.."
base=${1:-}
if [ -z "$base" ] || [ -z "${base//0/}" ] || ! git cat-file -e "$base^{commit}" 2>/dev/null; then
  echo "true"; echo "model deps: base '$base' unknown, full regeneration" >&2; exit 0; fi
files=$( { for r in CosimExt ProgCosim TorchSumModel; do python3 ci/model_hash.py --list "$r"; done
  printf '%s\n' vendor/code-verification lean-toolchain lake-manifest.json lakefile.toml \
    tests/fp_cosim/params.sh tests/fp_cosim/gen.c tests/fp_cosim/pgen.c tests/fp_cosim/progs.txt \
    tests/fp_cosim/digests.txt tests/fp_cosim/prog_digests.txt tests/conformance/gen_sum_cases.py \
    tests/conformance/model_digests.txt tests/conformance/model_neonWheel.txt.gz \
    ci/check_model_binding.sh ci/model_hash.py; } | sort -u)
changed=$(git diff --name-only "$base" HEAD -- $files)
if [ -n "$changed" ]; then echo "true"; echo "model deps changed since $base:" >&2; echo "$changed" >&2
else echo "false"; echo "model deps unchanged since $base" >&2; fi
