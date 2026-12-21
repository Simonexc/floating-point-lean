#!/usr/bin/env bash
# Decides whether CI must run the FULL model-binding regeneration (ci/check_model_binding.sh --full).
# Usage: ci/model_deps_changed.sh [VERIFIED_COMMIT...]
# VERIFIED_COMMITs are commits whose full regeneration PASSED in CI (the marker branches
# ci-results/model-full-ok-<sha>, pushed by the workflow's model-full-mark job only after all shards
# passed). Prints "false" only if some verified commit exists locally and no model dependency or
# committed expectation differs between it and HEAD; prints "true" otherwise. Fails closed: no
# verified commit, an unknown commit, or ANY error while computing the dependency list or the diff
# gives "true".
# The dependency list: every Lean source each model executable imports (ci/model_hash.py --list), the
# pinned vendor, toolchain and Lake files, the generators and corpora, every committed expectation, the
# binding scripts themselves, and the workflow file.
set -uo pipefail
cd "$(dirname "$0")/.."
full() { echo "true"; echo "model deps: $*; full regeneration" >&2; exit 0; }
deps() {
  set -euo pipefail
  for r in CosimExt ProgCosim TorchSumModel; do python3 ci/model_hash.py --list "$r"; done
  printf '%s\n' vendor/code-verification lean-toolchain lake-manifest.json lakefile.toml \
    tests/fp_cosim/params.sh tests/fp_cosim/gen.c tests/fp_cosim/pgen.c tests/fp_cosim/progs.txt \
    tests/fp_cosim/digests.txt tests/fp_cosim/prog_digests.txt tests/conformance/gen_sum_cases.py \
    tests/conformance/model_digests.txt tests/conformance/model_neonWheel.txt.gz \
    ci/check_model_binding.sh ci/model_hash.py ci/model_deps_changed.sh .github/workflows/ci.yml
}
files=$(deps) || full "computing the dependency list failed"
[ "$(wc -l <<< "$files")" -ge 20 ] || full "the dependency list is implausibly short"
for f in $files; do [ -e "$f" ] || full "dependency $f does not exist"; done
[ $# -gt 0 ] || full "no verified commit given"
for base in "$@"; do
  [[ "$base" =~ ^[0-9a-f]{40}$ ]] || { echo "model deps: ignoring malformed commit '$base'" >&2; continue; }
  git cat-file -e "$base^{commit}" 2>/dev/null || { echo "model deps: $base not in the history" >&2; continue; }
  if changed=$(git diff --name-only "$base" HEAD -- $files); then
    if [ -z "$changed" ]; then echo "false"; echo "model deps unchanged since verified $base" >&2; exit 0; fi
    echo "model deps changed since verified $base: $(echo $changed)" >&2
  else echo "model deps: git diff against $base failed" >&2; fi
done
full "no verified commit has the same model dependencies"
