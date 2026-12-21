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

# --- trap scan (tools/checks/scan_words.py: decided from the instruction words, not the text) ---
SW="python3 tools/checks/scan_words.py"
L=kernels/torch_sum/wheel/vis_float_SVE128.raw.s
lmut() { sed "$1" "$L" > "$2"; cmp -s "$L" "$2" && { echo "fixture setup failed: $1"; bad=1; }; }
must_pass trap_listing $SW --listing "$L"
must_pass trap_objects $SW --objects
# the ret at 0x33dc3b8 (d65f03c0) replaced by svc #0 (d4000001) under misleading text
lmut '0,/d65f03c0 .*$/s//d4000001     \t.word\t0xd4000001/' "$w/word.s";   must_fail trap_svc_as_word $SW --listing "$w/word.s"
lmut '0,/d65f03c0 .*$/s//d4000001     \tnop/' "$w/nop.s";                  must_fail trap_svc_as_nop $SW --listing "$w/nop.s"
lmut '0,/d65f03c0 .*$/s//d4000001     \tsvc\t#0x0/' "$w/svc.s";           must_fail trap_svc $SW --listing "$w/svc.s"
lmut '0,/d65f03c0 .*$/s//d4200000     \tret/' "$w/brk.s";                 must_fail trap_brk_as_ret $SW --listing "$w/brk.s"
lmut '0,/d65f03c0 .*$/s//d4400000     \tret/' "$w/hlt.s";                 must_fail trap_hlt_as_ret $SW --listing "$w/hlt.s"
lmut '0,/d65f03c0 .*$/s//d4000002     \tret/' "$w/hvc.s";                 must_fail trap_hvc_as_ret $SW --listing "$w/hvc.s"
lmut '0,/d65f03c0 .*$/s//00000000     \tret/' "$w/udf.s";                 must_fail trap_udf_as_ret $SW --listing "$w/udf.s"
lmut '0,/d65f03c0 .*$/s//deadbeef     \tret/' "$w/undec.s";               must_fail trap_undecodable_as_ret $SW --listing "$w/undec.s"
lmut '0,/d65f03c0 .*$/s//d65f03c0     \tret\n\t...\n/' "$w/ell.s";          must_fail trap_unrecognised_line $SW --listing "$w/ell.s"
lmut '0,/^ 33dc3b8:.*$/{/^ 33dc3b8:.*$/d}' "$w/gap.s";                     must_fail trap_listing_gap $SW --listing "$w/gap.s"
: > "$w/empty.s";                                                          must_fail trap_empty_listing $SW --listing "$w/empty.s"
must_fail trap_objdump_fails env OBJDUMP=false $SW --listing "$L"
must_fail trap_objdump_missing env OBJDUMP=/nonexistent/objdump $SW --listing "$L"
must_fail trap_missing_file $SW --listing "$w/nonexistent.s"
printf '#!/bin/sh\nexit 0\n' > "$w/silentobjdump"; chmod +x "$w/silentobjdump"
must_fail trap_objdump_prints_nothing env OBJDUMP="$w/silentobjdump" $SW --listing "$L"
must_fail trap_lib_missing $SW --lib "$w/nonexistent.so"

# --- source lint (ci/lint.sh) ---
mkdir -p "$w/lint"
lintcase() { printf '%s\n' "$2" > "$w/lint/$1.lean"; must_fail "lint_$1" ci/lint.sh "$w/lint/$1.lean"; rm "$w/lint/$1.lean"; }
lintcase sorryAx_def 'def bad : False := sorryAx False false'
lintcase axiom_after_in 'set_option autoImplicit false in axiom plantAx : 1 = 2'
lintcase private_axiom 'private axiom foo : False'
lintcase admit 'theorem t : True := by admit'
lintcase native 'theorem t : 2 + 2 = 4 := by native_decide'
lintcase axiom_multiline $'axiom\n  foo : False'
lintcase axiom_unicode 'axiom α₁ : False'
lintcase axiom_guillemets 'axiom «x y» : False'
lintcase axiom_in_newline $'set_option autoImplicit false in\naxiom foo : False'
printf '/- axiom foo : False -/\ndef s := "axiom foo"\n#print axioms s\n' > "$w/lint/ok2.lean"; must_pass lint_axiom_in_comment_string ci/lint.sh "$w/lint/ok2.lean"
printf 'theorem t : True := trivial\n-- a comment that mentions sorry\n' > "$w/lint/ok.lean"; must_pass lint_clean ci/lint.sh "$w/lint/ok.lean"

# --- full-regeneration decision (ci/model_deps_changed.sh: "true" unless a verified commit matches) ---
is_true() { [ "$("$@" 2>/dev/null)" = true ]; }   # passes iff the decision is a full regeneration
H=$(git rev-parse HEAD)
must_pass deps_head_verified_is_false bash -c "[ \"\$(ci/model_deps_changed.sh $H 2>/dev/null)\" = false ]"
must_pass deps_no_verified_commit is_true ci/model_deps_changed.sh
must_pass deps_malformed_commit is_true ci/model_deps_changed.sh zz
must_pass deps_unknown_commit is_true ci/model_deps_changed.sh 0123456789012345678901234567890123456789
mkdir -p "$w/bin"; printf '#!/bin/sh\nexit 3\n' > "$w/bin/python3"; chmod +x "$w/bin/python3"
must_pass deps_list_fails_is_full is_true env PATH="$w/bin:$PATH" ci/model_deps_changed.sh "$H"
printf 'import A.B\n  C.D -- c\n/- E.F -/ import\n  G\ndef x := 1\nimport H\n' > "$w/m.lean"
must_pass model_hash_multiline_import python3 -c "
import importlib.util, sys
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
got = m.imports('$w/m.lean'); sys.exit(0 if {'A.B', 'C.D', 'G'} <= set(got) and 'E.F' not in got else 1)"
printf 'import A\n/- open\n' > "$w/m2.lean"
must_fail model_hash_unterminated_comment python3 -c "
import importlib.util
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
m.imports('$w/m2.lean')"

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
