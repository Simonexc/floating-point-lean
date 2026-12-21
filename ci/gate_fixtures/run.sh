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
# mock disassemblers (round 4): the decode text after each word decides; a data directive or a
# missing mnemonic is undecodable, whatever the word
mockdis() {  # mockdis FILE TEXT: an objdump stand-in printing "addr: word TEXT" for every word
  printf '#!/usr/bin/env python3\nimport struct, sys\nb = open(sys.argv[-1], "rb").read()\nfor k in range(0, len(b), 4):\n    w = struct.unpack_from("<I", b, k)[0]\n    print("%%8x:\\t%%08x \\t%s" %% (k, w%s))\n' "$2" "$3" > "$1"; chmod +x "$1"; }
mockdis "$w/dis_word" '.word\t0x%08x' ', w'; must_fail trap_decode_word_directive env OBJDUMP="$w/dis_word" $SW --listing "$L"
mockdis "$w/dis_long" '.long\t0x%08x' ', w'; must_fail trap_decode_long_directive env OBJDUMP="$w/dis_long" $SW --listing "$L"
mockdis "$w/dis_none" '' '';                 must_fail trap_decode_no_mnemonic env OBJDUMP="$w/dis_none" $SW --listing "$L"
mockdis "$w/dis_nop" 'nop' '';               must_pass trap_decode_mock_mnemonic env OBJDUMP="$w/dis_nop" $SW --listing "$L"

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
lintcase axiom_guillemets_nospace 'axiom«x y» : False'
lintcase axiom_guillemets_nospace2 'axiom«foo» : False'
lintcase axiom_after_raw_string $'def s := r#"a " b"#\naxiom\n  foo : False'
lintcase axiom_after_char_literal $'def c := \'\\"\'\naxiom foo : False'
printf 'def s := r#"axiom foo : False"#\ndef c := %sa%s\ndef x%s := "axiom y"\n' "'" "'" "'" > "$w/lint/ok3.lean"; must_pass lint_axiom_in_raw_string ci/lint.sh "$w/lint/ok3.lean"
printf '/- axiom foo : False -/\ndef s := "axiom foo"\n#print axioms s\n' > "$w/lint/ok2.lean"; must_pass lint_axiom_in_comment_string ci/lint.sh "$w/lint/ok2.lean"
printf 'theorem t : True := trivial\n-- a comment that mentions sorry\n' > "$w/lint/ok.lean"; must_pass lint_clean ci/lint.sh "$w/lint/ok.lean"

# --- wheel negative controls (ci/arm/neg_control.sh, used by ci/arm/torch_sum_conformance.sh) ---
# the controls must not be vacuous: a "checker" that accepts, or fails without the expected
# diagnostic, or does not exist, must be reported as a FAIL
must_fail negctl_checker_true ci/arm/neg_control.sh changed_word 'words differ from the library' true
must_fail negctl_checker_false ci/arm/neg_control.sh changed_word 'words differ from the library' false
must_fail negctl_label_as_command ci/arm/neg_control.sh changed_word 'words differ from the library' changed_word
must_fail negctl_wrong_diagnostic ci/arm/neg_control.sh missing_listing 'missing \[' sh -c 'echo "FAIL: something else"; exit 1'
must_pass negctl_expected_diagnostic ci/arm/neg_control.sh missing_listing 'missing \[' sh -c "echo \"FAIL: listings differ from the manifest: missing ['x.raw.s'], extra []\"; exit 1"

# --- full-regeneration decision (ci/model_deps_changed.sh: "true" unless a verified commit matches) ---
is_true() { [ "$("$@" 2>/dev/null)" = true ]; }   # passes iff the decision is a full regeneration
H=$(git rev-parse HEAD)
must_pass deps_head_verified_is_false bash -c "[ \"\$(ci/model_deps_changed.sh $H 2>/dev/null)\" = false ]"
must_pass deps_no_verified_commit is_true ci/model_deps_changed.sh
must_pass deps_malformed_commit is_true ci/model_deps_changed.sh zz
must_pass deps_unknown_commit is_true ci/model_deps_changed.sh 0123456789012345678901234567890123456789
mkdir -p "$w/bin"; printf '#!/bin/sh\nexit 3\n' > "$w/bin/python3"; chmod +x "$w/bin/python3"
must_pass deps_list_fails_is_full is_true env PATH="$w/bin:$PATH" ci/model_deps_changed.sh "$H"
# round 4 (B13): ONE failing dependency query must also give a full regeneration
PYREAL=$(command -v python3); SEQREAL=$(command -v seq)
mkdir -p "$w/bin1" "$w/bin2" "$w/bin3" "$w/bin4"
printf '#!/bin/bash\n[[ "$*" == *"--list CosimExt"* ]] && exit 3\nexec %s "$@"\n' "$PYREAL" > "$w/bin1/python3"; chmod +x "$w/bin1/python3"
must_pass deps_one_query_fails_is_full is_true env PATH="$w/bin1:$PATH" ci/model_deps_changed.sh "$H"
printf '#!/bin/bash\n[[ "$*" == *"--list CosimExt"* ]] && exit 0\nexec %s "$@"\n' "$PYREAL" > "$w/bin4/python3"; chmod +x "$w/bin4/python3"
must_pass deps_one_query_empty_is_full is_true env PATH="$w/bin4:$PATH" ci/model_deps_changed.sh "$H"
# a marker whose name does not match its target is ignored (so no verified commit: full)
printf '%s\trefs/heads/ci-results/model-full-ok-%s\n' "$(git rev-parse HEAD~1 2>/dev/null || echo 0000000000000000000000000000000000000000)" "$H" > "$w/markers_bad"
must_pass deps_marker_name_target_differ is_true ci/model_deps_changed.sh --markers "$w/markers_bad"
printf '%s\trefs/heads/ci-results/model-full-ok-%s\n' "$H" "$H" > "$w/markers_ok"
must_pass deps_marker_valid_is_false bash -c "[ \"\$(ci/model_deps_changed.sh --markers $w/markers_ok 2>/dev/null)\" = false ]"
# job enumeration (ci/check_model_binding.sh): a failing or shortened chunk query must fail the gate
# before any chunk runs (the enumeration is checked against independently computed counts)
printf '#!/bin/bash\nexit 1\n' > "$w/bin2/seq"; chmod +x "$w/bin2/seq"
must_fail binding_seq_fails env PATH="$w/bin2:$PATH" ci/check_model_binding.sh --full 9 12
printf '#!/bin/bash\n%s "$@" | head -n -1\n' "$SEQREAL" > "$w/bin3/seq"; chmod +x "$w/bin3/seq"
must_fail binding_seq_shortened env PATH="$w/bin3:$PATH" ci/check_model_binding.sh --full 9 12
printf '#!/bin/bash\n[[ "$*" == *hashlib* ]] && { echo 0; exit 0; }\nexec %s "$@"\n' "$PYREAL" > "$w/bin3/python3"; chmod +x "$w/bin3/python3"
must_fail binding_sample_shortened env PATH="$w/bin3:$PATH" ci/check_model_binding.sh
printf 'import A.B\n  C.D -- c\n/- E.F -/ import\n  G\ndef x := 1\nimport H\n' > "$w/m.lean"
printf 'import\nLean\nimport\nFPLean.Trusted.ISAExt\n' > "$w/m3.lean"
must_pass model_hash_bare_newline_import python3 -c "
import importlib.util, sys
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
sys.exit(0 if m.imports('$w/m3.lean') == ['Lean', 'FPLean.Trusted.ISAExt'] else 1)"
printf 'import \xc2\xabFoo\xc2\xbb\n' > "$w/m4.lean"
must_fail model_hash_guillemet_import python3 -c "
import importlib.util
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
m.imports('$w/m4.lean')"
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
