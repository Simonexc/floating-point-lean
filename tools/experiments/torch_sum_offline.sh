#!/bin/bash
# ARM side of the torch.sum conformance test (Phase 0 item 0.5; see reports/phase0/l1_model.md).
# Usage: tools/experiments/torch_sum_offline.sh OUTDIR [SEED] [SCALE]   (env GEN_EXTRA, GEN_TAG)
# Installs torch 2.16.0 (CPU wheel), generates the cases deterministically, runs torch.sum on every
# case single-threaded, once with the default dispatch (SVE128 on the GitHub Neoverse-N2 runner) and
# once with ATEN_CPU_CAPABILITY=default, and writes into OUTDIR/torch_sum/:
#   cases.sha256                 sha256 of the generated case file (must equal the VM's)
#   torch_sum_<cap>.txt.gz       one 8-hex-digit result per case, gzip -n
#   torch_sum_<cap>.txt.gz.sha256, torch_sum_<cap>.meta (torch version, git version, capability)
#   summary.txt                  counts, timings, and whether the two runs agree
#   compare_<cap>.txt            tests/conformance/compare_sum.py against the Lean model
# OFFLINE EXPERIMENT ONLY (not a CI gate): non-default corpora (GEN_EXTRA, e.g. --lp5-only, SEED,
# SCALE). The mandatory gate is ci/arm/torch_sum_conformance.sh, which takes no such options.
# The runner's CPU (lscpu "Model name") is recorded in summary.txt.
set -euo pipefail
out=$1; seed=${2:-20261221}; scale=${3:-1.0}
here=$(cd "$(dirname "$0")/../.." && pwd)
dir="$out/torch_sum${GEN_TAG:-}"; mkdir -p "$dir"
work=$(mktemp -d)
log() { echo "[$(date -u +%H:%M:%S)] $*" | tee -a "$dir/summary.txt"; }

log "seed $seed scale $scale host $(uname -m) cpu '$(lscpu | sed -n 's/^Model name: *//p' | head -1)' python $(python3 --version 2>&1)"
pipi() { python3 -m pip install --quiet --index-url https://download.pytorch.org/whl/cpu "$@" torch==2.16.0; }
# On the CI runner only, fall back to overriding PEP 668 (the runner is thrown away afterwards).
pipi || { [ -n "${CI:-}" ] && pipi --break-system-packages; }
python3 -c "import torch; print(torch.__version__, torch.version.git_version)" | tee -a "$dir/summary.txt"

t0=$(date +%s)
python3 "$here/tests/conformance/gen_sum_cases.py" --seed "$seed" --scale "$scale" ${GEN_EXTRA:-} > "$work/cases.txt"
(cd "$work" && sha256sum cases.txt) | tee "$dir/cases.sha256"
log "generated $(wc -l < "$work/cases.txt") cases, $(stat -c %s "$work/cases.txt") bytes in $(( $(date +%s) - t0 ))s"

run() {  # run NAME ENV-ARGS... (passed to env)
  local name=$1; shift
  local t=$(date +%s)
  env "$@" python3 "$here/tests/conformance/run_torch_sum.py" "$work/cases.txt" "$work/torch_sum_$name.txt" \
    2> "$work/err_$name.txt" || { cat "$work/err_$name.txt" >> "$dir/summary.txt"; return 1; }
  cp "$work/torch_sum_$name.txt.meta" "$dir/torch_sum_$name.meta"
  gzip -n -c "$work/torch_sum_$name.txt" > "$dir/torch_sum_$name.txt.gz"
  (cd "$dir" && sha256sum "torch_sum_$name.txt.gz" > "torch_sum_$name.txt.gz.sha256")
  log "$name: $(cat "$dir/torch_sum_$name.meta" | tr -d '\n'), $(wc -l < "$work/torch_sum_$name.txt") results in $(( $(date +%s) - t ))s"
}
# The two runs are independent single-threaded processes; run them side by side.
run auto -u ATEN_CPU_CAPABILITY & p1=$!
run default ATEN_CPU_CAPABILITY=default & p2=$!
rc=0; wait $p1 || rc=1; wait $p2 || rc=1
if [ $rc = 0 ]; then
  if cmp -s "$work/torch_sum_auto.txt" "$work/torch_sum_default.txt"; then
    log "auto and default results are identical"
  else
    log "auto and default results DIFFER in $(paste -d' ' "$work/torch_sum_auto.txt" "$work/torch_sum_default.txt" | awk '($1 "") != ($2 "")' | wc -l) cases"
  fi
fi
log "offline experiment: no gate; compare with the Lean model offline (tests/conformance/compare_sum.py)"
rm -rf "$work"
log "RESULT: $([ $rc = 0 ] && echo PASS || echo FAIL)"
exit $rc
