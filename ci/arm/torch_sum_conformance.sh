#!/bin/bash
# ARM side of the torch.sum conformance test (Phase 0 item 0.5; see reports/phase0/l1_model.md).
# Usage: ci/arm/torch_sum_conformance.sh OUTDIR [SEED] [SCALE]
# Installs torch 2.16.0 (CPU wheel), generates the cases deterministically, runs torch.sum on every
# case single-threaded, once with the default dispatch (SVE128 on the GitHub Neoverse-N2 runner) and
# once with ATEN_CPU_CAPABILITY=default, and writes into OUTDIR/torch_sum/:
#   cases.sha256                 sha256 of the generated case file (must equal the VM's)
#   torch_sum_<cap>.txt.gz       one 8-hex-digit result per case, gzip -n
#   torch_sum_<cap>.txt.gz.sha256, torch_sum_<cap>.meta (torch version, git version, capability)
#   summary.txt                  counts, timings, and whether the two runs agree
#   compare_<cap>.txt            tests/conformance/compare_sum.py against the Lean model
# **Gate:** with the default corpus (no GEN_EXTRA), the case file must have the sha256 recorded in
# tests/conformance/model_digests.txt, and each torch run must equal the committed Lean model output
# tests/conformance/model_neonWheel.txt.gz bit for bit (compare_sum.py: any mismatch, malformed line
# or length difference fails). Exit status 0 iff all of that holds.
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
    log "auto and default results DIFFER in $(paste -d' ' "$work/torch_sum_auto.txt" "$work/torch_sum_default.txt" | awk '$1!=$2' | wc -l) cases"
  fi
fi
if [ $rc = 0 ] && [ -z "${GEN_EXTRA:-}" ] && [ "$seed $scale" = "20261221 1.0" ]; then
  d="$here/tests/conformance/model_digests.txt"
  # TRUSTED.md T-6a: on a CPU with SVE (max VL 128) and BF16, the auto run must use SVE128 and the
  # forced run DEFAULT; otherwise the gate would silently test DEFAULT twice.
  if grep -qw sve /proc/cpuinfo && grep -qw bf16 /proc/cpuinfo; then
    grep -q "capability SVE128" "$dir/torch_sum_auto.meta" || { log "FAIL: auto run did not use SVE128: $(cat "$dir/torch_sum_auto.meta")"; rc=1; }
  fi
  grep -q "capability DEFAULT" "$dir/torch_sum_default.meta" || { log "FAIL: forced run did not use DEFAULT"; rc=1; }
  if [ "$(cut -c1-64 "$dir/cases.sha256")" != "$(sed -n 's/^cases-sha256 //p' "$d")" ]; then
    log "FAIL: case file sha256 differs from $d"; rc=1
  fi
  for name in auto default; do
    if python3 "$here/tests/conformance/compare_sum.py" "$work/cases.txt" \
         "$here/tests/conformance/model_neonWheel.txt.gz" "$work/torch_sum_$name.txt" \
         > "$dir/compare_$name.txt" 2>&1; then
      log "$name vs Lean model (neonWheel): $(grep '^cases' "$dir/compare_$name.txt")"
    else
      log "FAIL: $name vs Lean model (neonWheel): $(grep '^cases' "$dir/compare_$name.txt")"; rc=1
    fi
  done
elif [ $rc = 0 ]; then
  log "non-default corpus: no committed Lean expectations, compare offline (compare_sum.py)"
fi
rm -rf "$work"
log "RESULT: $([ $rc = 0 ] && echo PASS || echo FAIL)"
exit $rc
