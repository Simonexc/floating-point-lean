#!/usr/bin/env bash
# TRUSTED.md T-4: the code our T1 statements are about contains no supervisor-call or trap
# instruction (svc, hvc, smc, brk, hlt, udf), so the modelled Linux syscall table of
# `Program.pureMem` is never entered by it.
#
# Scanned: the .text of the spike objects (disassembled here), and the disassembled wheel functions
# vis_float_* and cascade_sum_float_loop_* (kernels/torch_sum/wheel/*.raw.s). The .raw.s listings are
# chained to the wheel's bytes by tools/checks/wheel_bytes.py (every listed word equals the byte at
# its address in the pinned libtorch_cpu.so). Not scanned: code reached by calls out of these
# functions (cascade_sum_float_loop_* calls multi_row_sum; see TRUSTED.md T-4).
#
# Fails closed: a missing or failing disassembler, an empty listing, or any word the disassembler
# cannot decode (".inst", "<unknown>", "undefined") is a failure, as is any trap mnemonic.
#
# Env: OBJDUMP (default aarch64-linux-gnu-objdump). Args: optional list of files to check instead of
# the default set (objects *.o are disassembled, anything else is read as a listing).
set -uo pipefail
cd "$(dirname "$0")/../.."
OBJDUMP=${OBJDUMP:-aarch64-linux-gnu-objdump}
trap_pat='[[:space:]](svc|hvc|smc|brk|hlt|udf|dcps[123])([[:space:]]|$)'
undec_pat='\.inst|<unknown>|\(bad\)|undefined'
insn_pat='^ *[0-9a-f]+:[[:space:]]+[0-9a-f]{8}[[:space:]]'
rc=0
fail() { echo "FAIL: $*"; rc=1; }
check_listing() {  # NAME FILE
  local name=$1 f=$2 n t u
  n=$(grep -cE "$insn_pat" "$f")
  t=$(grep -E "$insn_pat" "$f" | grep -cE "$trap_pat")
  u=$(grep -E "$insn_pat" "$f" | grep -cE "$undec_pat")
  echo "$name: $n instructions, $t trap, $u undecodable"
  [ "$n" -gt 0 ] || fail "$name: no instructions found"
  [ "$t" = 0 ] || { fail "$name: trap instructions"; grep -E "$insn_pat" "$f" | grep -E "$trap_pat" | head -5; }
  [ "$u" = 0 ] || { fail "$name: undecodable words"; grep -E "$insn_pat" "$f" | grep -E "$undec_pat" | head -5; }
}
if [ $# -gt 0 ]; then files=("$@"); else
  files=(kernels/spike_*/*.o kernels/torch_sum/wheel/*.raw.s)
fi
[ ${#files[@]} -gt 0 ] || fail "nothing to check"
tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT
for f in "${files[@]}"; do
  [ -f "$f" ] || { fail "$f: missing"; continue; }
  case "$f" in
    *.o)
      command -v "$OBJDUMP" > /dev/null || { fail "disassembler '$OBJDUMP' not found"; continue; }
      if ! "$OBJDUMP" -d "$f" > "$tmp" 2>&1; then fail "$f: $OBJDUMP exited non-zero"; continue; fi
      check_listing "$f" "$tmp" ;;
    *) check_listing "$f" "$f" ;;
  esac
done
echo "no_trap_insns: $([ $rc = 0 ] && echo PASS || echo FAIL)"
exit $rc
