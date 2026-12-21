#!/usr/bin/env bash
# Model side of the torch.sum conformance gate: regenerate the committed expectations
#   tests/conformance/model_neonWheel.txt.gz   one 8-hex-digit result per case (gzip -9n)
#   tests/conformance/model_digests.txt        corpus parameters, sha256 of the case file, model hash
#                                              (ci/model_hash.py TorchSumModel), sha256 and line count
#                                              of the uncompressed output of each model variant
# from the current Lean model (lake exe torchsum_model --check). Variant `neon` (source operand order)
# is recorded as a digest only, for the record of the operand-order experiment.
# Usage: tests/conformance/model_outputs.sh [JOBS]      (on any host; about 2 min with 48 jobs)
# CI: the ARM job compares torch.sum against model_neonWheel.txt.gz (ci/arm/torch_sum_conformance.sh);
# the Lean job checks the model hash and regenerates a sample (ci/check_model_binding.sh).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd)
jobs=${1:-$(nproc)}
seed=20261221; scale=1.0
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
(cd "$root" && lake build torchsum_model >/dev/null)
model="$root/.lake/build/bin/torchsum_model"
python3 "$here/gen_sum_cases.py" --seed "$seed" --scale "$scale" > "$work/cases.txt"
cases_sha=$(sha256sum < "$work/cases.txt" | cut -c1-64)
(cd "$work" && split -n l/"$jobs" -d -a 3 cases.txt p_)
for v in neon-wheel neon; do
  ls "$work"/p_??? | xargs -P "$jobs" -I{} sh -c "'$model' --check --variant $v < {} > {}.$v"
  cat "$work"/p_???.$v > "$work/model_$v.txt"
done
[ "$(wc -l < "$work/model_neon-wheel.txt")" = "$(wc -l < "$work/cases.txt")" ] || { echo "model output length differs" >&2; exit 1; }
gzip -9n -c "$work/model_neon-wheel.txt" > "$here/model_neonWheel.txt.gz"
{
  echo "# torch.sum conformance expectations (tests/conformance/model_outputs.sh)."
  echo "corpus gen_sum_cases.py --seed $seed --scale $scale"
  echo "cases-sha256 $cases_sha"
  echo "cases $(wc -l < "$work/cases.txt")"
  echo "model-hash $(python3 "$root/ci/model_hash.py" TorchSumModel)"
  for v in neon-wheel neon; do
    echo "output $v $(sha256sum < "$work/model_$v.txt" | cut -c1-64) $(wc -l < "$work/model_$v.txt")"
  done
} > "$here/model_digests.txt"
cat "$here/model_digests.txt"
