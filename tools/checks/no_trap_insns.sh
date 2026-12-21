#!/usr/bin/env bash
# TRUSTED.md T-4: the code our T1 statements are about contains no supervisor-call or trap
# instruction (svc, hvc, smc, brk, hlt, udf), so the modelled Linux syscall table of
# `Program.pureMem` is never entered by it. Checks the spike objects' .text and the disassembled
# wheel functions (vis_float_* and cascade_sum_float_loop_* for SVE128/DEFAULT/SVE256).
set -euo pipefail
cd "$(dirname "$0")/../.."
pat='\s(svc|hvc|smc|brk|hlt|udf)\s'
rc=0
for o in kernels/spike_*/*.o; do
  n=$("${OBJDUMP:-aarch64-linux-gnu-objdump}" -d "$o" | grep -cE "$pat" || true)
  echo "$o: $n trap instructions"; [ "$n" = 0 ] || rc=1
done
for s in kernels/torch_sum/wheel/*.raw.s; do
  n=$(grep -cE "$pat" "$s" || true)
  echo "$s: $n trap instructions"; [ "$n" = 0 ] || rc=1
done
exit $rc
