#!/usr/bin/env bash
# ARM-runner gates and experiments (called by the arm-cosim CI job with the output dir as $1).
# Every gate below runs on every push; the script exits non-zero if ANY of them fails, and the CI
# step is not continue-on-error, so a mismatch fails the workflow.
# Done one-offs: Phase 0.2 dispatch probe (tools/wheel/dispatch_probe.py) -> reports/phase0/hw/;
#   level_power=5 conformance (offline experiment, not a gate):
#   GEN_EXTRA=--lp5-only GEN_TAG=_lp5 tools/experiments/torch_sum_offline.sh OUT.
set -uo pipefail
OUT="${1:?output dir}"
mkdir -p "$OUT"
status=0
gate() {  # gate NAME CMD...
  local name=$1; shift
  "$@"; local rc=$?
  echo "$name exit $rc" >> "$OUT/experiments_status.txt"
  [ $rc = 0 ] || status=1
}
lscpu | sed -n 's/^Model name: *//p' | head -1 > "$OUT/cpu.txt"
# FP instruction cosim (scalar FADD, vector FADD .4S, FADDA, FADDP), 10^7 cases per form.
gate fp_cosim ci/arm/fp_cosim.sh "$OUT"
# Data-path program cosim (lane moves, Q/D/S/X loads and stores, integer forms, whilelo+NZCV, ld1w,
# the SVE128 tail loop), 10^7 cases per program.
gate prog_cosim ci/arm/prog_cosim.sh "$OUT"
# TRUSTED.md T-4: no trap or undecodable instruction, decided from the words: spike objects and every
# manifest range read from the installed library.
lib=$(python3 -c "import torch, os; print(os.path.join(os.path.dirname(torch.__file__), 'lib', 'libtorch_cpu.so'))" || echo /missing/libtorch_cpu.so)
gate no_trap_insns env OBJDUMP=objdump tools/checks/no_trap_insns.sh "$lib"
# torch.sum L1 conformance against the committed Lean model output (1,045,293 cases).
gate torch_sum_conformance ci/arm/torch_sum_conformance.sh "$OUT"
echo "overall exit $status" >> "$OUT/experiments_status.txt"
exit $status
