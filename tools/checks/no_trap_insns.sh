#!/usr/bin/env bash
# TRUSTED.md T-4: the code our T1 statements are about contains no trap or undecodable instruction
# (svc, hvc, smc, brk, hlt, dcps, tcancel, udf, or a word the disassembler cannot decode), so the
# modelled Linux syscall table of `Program.pureMem` is never entered by it.
#
# Decided from the instruction WORDS (tools/checks/scan_words.py), never from mnemonic text:
#  - the spike objects: every word of every executable section;
#  - the wheel functions: with LIB given, every word of every manifest range
#    (kernels/torch_sum/wheel/bytes.sha256) read from the library itself; without LIB, the words of
#    the listings, which tools/checks/wheel_bytes.py ties to the library bytes.
# Not scanned: code reached by calls out of these functions (TRUSTED.md T-4).
# Fails closed on any error (missing disassembler or library, malformed listing, size mismatch).
# Usage: tools/checks/no_trap_insns.sh [LIBTORCH_CPU_SO]   Env OBJDUMP (default aarch64-linux-gnu-objdump).
set -uo pipefail
cd "$(dirname "$0")/../.."
rc=0
python3 tools/checks/scan_words.py --objects || rc=1
if [ $# -ge 1 ]; then python3 tools/checks/scan_words.py --lib "$1" || rc=1
else python3 tools/checks/scan_words.py --listing kernels/torch_sum/wheel/*.raw.s || rc=1; fi
echo "no_trap_insns: $([ $rc = 0 ] && echo PASS || echo FAIL)"
exit $rc
