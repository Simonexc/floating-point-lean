#!/usr/bin/env bash
# Negative fixtures for the comparison gates (each case must make its gate FAIL) plus one positive
# control each. Run by the Lean CI job; needs no ARM hardware.
set -uo pipefail
cd "$(dirname "$0")/../.."
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
bad=0
must_fail() { local name=$1; shift; if "$@" > "$w/out" 2>&1; then echo "FIXTURE NOT CAUGHT: $name"; cat "$w/out"; bad=1; else echo "fixture $name: fails as required"; fi; }
must_pass() { local name=$1; shift; if "$@" > "$w/out" 2>&1; then echo "control $name: passes"; else echo "CONTROL FAILED: $name"; cat "$w/out"; bad=1; fi; }

# --- scalar FADD comparison (ci/compare_exact.sh, as used by the arm-cosim job) ---
E=tests/fp_cosim/expected_fadd32.txt; N=$(wc -l < tests/fp_cosim/cases_fadd32.txt); RE='[0-9a-f]{8} [0-9a-f]{2}'
mut() { sed "$1" "$E" > "$w/hw.txt"; cmp -s "$E" "$w/hw.txt" && { echo "fixture setup failed: $1"; bad=1; }; }
must_pass scalar_identical ci/compare_exact.sh "$E" "$E" "$N" "$RE"
mut '1055s/^042570e0 /00042570 /'; must_fail scalar_042570e0_to_00042570 ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '1010s/^61e55830 /61e55831 /'; must_fail scalar_61e55830_to_61e55831 ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '5s/ 00$/ 10/';                must_fail scalar_flags ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '$d';                          must_fail scalar_truncated ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '$p';                          must_fail scalar_extra_line ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '7s/^.*$/garbage/';            must_fail scalar_malformed ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
head -c -1 "$E" > "$w/hw.txt";     must_fail scalar_no_final_newline ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"

# --- trap scan (tools/checks/no_trap_insns.sh) ---
L=kernels/torch_sum/wheel/vis_float_SVE128.raw.s
lmut() { sed "$1" "$L" > "$2"; cmp -s "$L" "$2" && { echo "fixture setup failed: $1"; bad=1; }; }
must_pass trap_listing tools/checks/no_trap_insns.sh "$L"
lmut '0,/d65f03c0 .*$/s//d4000001     \tsvc\t#0x0/' "$w/svc.s";        must_fail trap_svc tools/checks/no_trap_insns.sh "$w/svc.s"
lmut '0,/d65f03c0 .*$/s//00000000     \tudf\t#0x0/' "$w/udf.s";        must_fail trap_udf tools/checks/no_trap_insns.sh "$w/udf.s"
lmut '0,/d65f03c0 .*$/s//deadbeef     \t.inst\t0xdeadbeef/' "$w/inst.s"; must_fail trap_inst tools/checks/no_trap_insns.sh "$w/inst.s"
lmut '0,/d65f03c0 .*$/s//deadbeef     \t<unknown>/' "$w/unk.s";         must_fail trap_unknown tools/checks/no_trap_insns.sh "$w/unk.s"
: > "$w/empty.s";                                                          must_fail trap_empty_listing tools/checks/no_trap_insns.sh "$w/empty.s"
O=kernels/spike_add/add.o
must_fail trap_objdump_fails env OBJDUMP=false tools/checks/no_trap_insns.sh "$O"
must_fail trap_objdump_missing env OBJDUMP=/nonexistent/objdump tools/checks/no_trap_insns.sh "$O"
must_fail trap_missing_file tools/checks/no_trap_insns.sh "$w/nonexistent.o"
printf '#!/bin/sh\necho "   0:\td4000001 \tsvc\t#0x0"\n' > "$w/fakeobjdump"; chmod +x "$w/fakeobjdump"
must_fail trap_svc_in_object env OBJDUMP="$w/fakeobjdump" tools/checks/no_trap_insns.sh "$O"

# --- source lint (ci/lint.sh) ---
mkdir -p "$w/lint"
lintcase() { printf '%s\n' "$2" > "$w/lint/$1.lean"; must_fail "lint_$1" ci/lint.sh "$w/lint/$1.lean"; rm "$w/lint/$1.lean"; }
lintcase sorryAx_def 'def bad : False := sorryAx False false'
lintcase axiom_after_in 'set_option autoImplicit false in axiom plantAx : 1 = 2'
lintcase private_axiom 'private axiom foo : False'
lintcase admit 'theorem t : True := by admit'
lintcase native 'theorem t : 2 + 2 = 4 := by native_decide'
printf 'theorem t : True := trivial\n-- a comment that mentions sorry\n' > "$w/lint/ok.lean"; must_pass lint_clean ci/lint.sh "$w/lint/ok.lean"

# --- headline theorem types (ci/check_required_types.sh; needs the axiom audit's output) ---
TY=.lake/work/audit/required_types.txt
if [ -s "$TY" ]; then
  must_pass types_as_recorded ci/check_required_types.sh "$TY"
  # a headline theorem replaced by a weaker one of the same name (its type becomes `True`)
  awk -F'\t' 'NR == 1 { print $1 "\tTrue"; next } { print }' "$TY" > "$w/types.txt"
  must_fail types_weakened ci/check_required_types.sh "$w/types.txt"
  sed '$d' "$TY" > "$w/types2.txt"; must_fail types_missing_one ci/check_required_types.sh "$w/types2.txt"
else echo "FIXTURE SETUP: $TY missing (run the axiom audit first)"; bad=1; fi

[ $bad = 0 ] && echo "gate fixtures: all fail as required" || echo "gate fixtures: FAILED"
exit $bad
