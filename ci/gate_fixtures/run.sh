#!/usr/bin/env bash
# Negative fixtures for the comparison gates (each case must make its gate FAIL) plus one positive
# control each. Run by the Lean CI job; needs no ARM hardware.
set -uo pipefail
cd "$(dirname "$0")/../.."
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
bad=0
# must_fail NAME DIAG CMD...: CMD must exit nonzero AND print a line matching the extended regex DIAG
# (round 5): a fixture that fails for an unrelated reason is reported, not counted as caught.
must_fail() { local name=$1 diag=$2; shift 2
  if "$@" > "$w/out" 2>&1; then echo "FIXTURE NOT CAUGHT: $name"; cat "$w/out"; bad=1
  elif ! grep -Eq -- "$diag" "$w/out"; then echo "FIXTURE FAILED WITHOUT ITS DIAGNOSTIC /$diag/: $name"; cat "$w/out"; bad=1
  else echo "fixture $name: fails as required (/$diag/)"; fi; }
must_pass() { local name=$1; shift; if "$@" > "$w/out" 2>&1; then echo "control $name: passes"; else echo "CONTROL FAILED: $name"; cat "$w/out"; bad=1; fi; }

# --- scalar FADD comparison (ci/compare_exact.sh, as used by the arm-cosim job) ---
E=tests/fp_cosim/expected_fadd32.txt; N=$(wc -l < tests/fp_cosim/cases_fadd32.txt); RE='[0-9a-f]{8} [0-9a-f]{2}'
mut() { sed "$1" "$E" > "$w/hw.txt"; cmp -s "$E" "$w/hw.txt" && { echo "fixture setup failed: $1"; bad=1; }; }
must_pass scalar_identical ci/compare_exact.sh "$E" "$E" "$N" "$RE"
mut '1055s/^042570e0 /00042570 /'; must_fail scalar_042570e0_to_00042570 '^> 1055 00042570 00$' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '1010s/^61e55830 /61e55831 /'; must_fail scalar_61e55830_to_61e55831 '^> 1010 61e55831 00$' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '5s/ 00$/ 10/';                must_fail scalar_flags '^> 5 007fffff 10$' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '$d';                          must_fail scalar_truncated 'has 20728 lines, expected 20729' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '$p';                          must_fail scalar_extra_line 'has 20730 lines, expected 20729' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
mut '7s/^.*$/garbage/';            must_fail scalar_malformed 'has 1 malformed lines' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"
head -c -1 "$E" > "$w/hw.txt";     must_fail scalar_no_final_newline 'does not end in a newline' ci/compare_exact.sh "$E" "$w/hw.txt" "$N" "$RE"

# --- trap scan (tools/checks/scan_words.py: decided from the instruction words, not the text) ---
SW="python3 tools/checks/scan_words.py"
L=kernels/torch_sum/wheel/vis_float_SVE128.raw.s
lmut() { sed "$1" "$L" > "$2"; cmp -s "$L" "$2" && { echo "fixture setup failed: $1"; bad=1; }; }
must_pass trap_listing $SW --listing "$L"
must_pass trap_objects $SW --objects
# the ret at 0x33dc3b8 (d65f03c0) replaced by svc #0 (d4000001) under misleading text
lmut '0,/d65f03c0 .*$/s//d4000001     \t.word\t0xd4000001/' "$w/word.s";   must_fail trap_svc_as_word 'trap word d4000001 at offset 0x8' $SW --listing "$w/word.s"
lmut '0,/d65f03c0 .*$/s//d4000001     \tnop/' "$w/nop.s";                  must_fail trap_svc_as_nop 'trap word d4000001 at offset 0x8' $SW --listing "$w/nop.s"
lmut '0,/d65f03c0 .*$/s//d4000001     \tsvc\t#0x0/' "$w/svc.s";           must_fail trap_svc 'trap word d4000001 at offset 0x8' $SW --listing "$w/svc.s"
lmut '0,/d65f03c0 .*$/s//d4200000     \tret/' "$w/brk.s";                 must_fail trap_brk_as_ret 'trap word d4200000 at offset 0x8' $SW --listing "$w/brk.s"
lmut '0,/d65f03c0 .*$/s//d4400000     \tret/' "$w/hlt.s";                 must_fail trap_hlt_as_ret 'trap word d4400000 at offset 0x8' $SW --listing "$w/hlt.s"
lmut '0,/d65f03c0 .*$/s//d4000002     \tret/' "$w/hvc.s";                 must_fail trap_hvc_as_ret 'trap word d4000002 at offset 0x8' $SW --listing "$w/hvc.s"
lmut '0,/d65f03c0 .*$/s//00000000     \tret/' "$w/udf.s";                 must_fail trap_udf_as_ret 'udf word 00000000 at offset 0x8' $SW --listing "$w/udf.s"
lmut '0,/d65f03c0 .*$/s//deadbeef     \tret/' "$w/undec.s";               must_fail trap_undecodable_as_ret 'undecodable word deadbeef at offset 0x8' $SW --listing "$w/undec.s"
lmut '0,/d65f03c0 .*$/s//d65f03c0     \tret\n\t...\n/' "$w/ell.s";          must_fail trap_unrecognised_line 'ell.s:5: unrecognised line' $SW --listing "$w/ell.s"
lmut '0,/^ 33dc3b8:.*$/{/^ 33dc3b8:.*$/d}' "$w/gap.s";                     must_fail trap_listing_gap 'gap or overlap before 0x33dc3bc' $SW --listing "$w/gap.s"
: > "$w/empty.s";                                                          must_fail trap_empty_listing 'empty.s: no instructions' $SW --listing "$w/empty.s"
must_fail trap_objdump_fails '^FAIL: false exited 1' env OBJDUMP=false $SW --listing "$L"
must_fail trap_objdump_missing "disassembler '/nonexistent/objdump' not found" env OBJDUMP=/nonexistent/objdump $SW --listing "$L"
must_fail trap_missing_file 'No such file or directory: .*nonexistent\.s' $SW --listing "$w/nonexistent.s"
printf '#!/bin/sh\nexit 0\n' > "$w/silentobjdump"; chmod +x "$w/silentobjdump"
must_fail trap_objdump_prints_nothing 'printed 0 instruction lines for 369 words' env OBJDUMP="$w/silentobjdump" $SW --listing "$L"
must_fail trap_lib_missing 'No such file or directory: .*nonexistent\.so' $SW --lib "$w/nonexistent.so"
# mock disassemblers (round 4): the decode text after each word decides; a data directive or a
# missing mnemonic is undecodable, whatever the word
mockdis() {  # mockdis FILE TEXT: an objdump stand-in printing "addr: word TEXT" for every word
  printf '#!/usr/bin/env python3\nimport struct, sys\nb = open(sys.argv[-1], "rb").read()\nfor k in range(0, len(b), 4):\n    w = struct.unpack_from("<I", b, k)[0]\n    print("%%8x:\\t%%08x \\t%s" %% (k, w%s))\n' "$2" "$3" > "$1"; chmod +x "$1"; }
mockdis "$w/dis_word" '.word\t0x%08x' ', w'; must_fail trap_decode_word_directive 'undecodable word d65f03c0 at offset 0x8' env OBJDUMP="$w/dis_word" $SW --listing "$L"
mockdis "$w/dis_long" '.long\t0x%08x' ', w'; must_fail trap_decode_long_directive 'undecodable word d65f03c0 at offset 0x8' env OBJDUMP="$w/dis_long" $SW --listing "$L"
mockdis "$w/dis_none" '' '';                 must_fail trap_decode_no_mnemonic 'undecodable word d65f03c0 at offset 0x8' env OBJDUMP="$w/dis_none" $SW --listing "$L"
mockdis "$w/dis_nop" 'nop' '';               must_pass trap_decode_mock_mnemonic env OBJDUMP="$w/dis_nop" $SW --listing "$L"

# --- source lint (ci/lint.sh) ---
mkdir -p "$w/lint"
lintcase() {  # lintcase NAME axiom|forbidden TEXT
  local d; [ "$2" = axiom ] && d='^lint: axiom declaration found' || d='^lint: forbidden construct found'
  printf '%s\n' "$3" > "$w/lint/$1.lean"; must_fail "lint_$1" "$d" ci/lint.sh "$w/lint/$1.lean"; rm "$w/lint/$1.lean"; }
lintcase sorryAx_def forbidden 'def bad : False := sorryAx False false'
lintcase axiom_after_in axiom 'set_option autoImplicit false in axiom plantAx : 1 = 2'
lintcase private_axiom axiom 'private axiom foo : False'
lintcase admit forbidden 'theorem t : True := by admit'
lintcase native forbidden 'theorem t : 2 + 2 = 4 := by native_decide'
lintcase axiom_multiline axiom $'axiom\n  foo : False'
lintcase axiom_unicode axiom 'axiom α₁ : False'
lintcase axiom_guillemets axiom 'axiom «x y» : False'
lintcase axiom_in_newline axiom $'set_option autoImplicit false in\naxiom foo : False'
lintcase axiom_guillemets_nospace axiom 'axiom«x y» : False'
lintcase axiom_guillemets_nospace2 axiom 'axiom«foo» : False'
lintcase axiom_after_raw_string axiom $'def s := r#"a " b"#\naxiom\n  foo : False'
lintcase axiom_after_char_literal axiom $'def c := \'\\"\'\naxiom foo : False'
printf 'def s := r#"axiom foo : False"#\ndef c := %sa%s\ndef x%s := "axiom y"\n' "'" "'" "'" > "$w/lint/ok3.lean"; must_pass lint_axiom_in_raw_string ci/lint.sh "$w/lint/ok3.lean"
printf '/- axiom foo : False -/\ndef s := "axiom foo"\n#print axioms s\n' > "$w/lint/ok2.lean"; must_pass lint_axiom_in_comment_string ci/lint.sh "$w/lint/ok2.lean"
printf 'theorem t : True := trivial\n-- a comment that mentions sorry\n' > "$w/lint/ok.lean"; must_pass lint_clean ci/lint.sh "$w/lint/ok.lean"

# --- wheel negative controls (ci/arm/neg_control.sh, used by ci/arm/torch_sum_conformance.sh) ---
# the controls must not be vacuous: a "checker" that accepts, or fails without the expected
# diagnostic, or does not exist, must be reported as a FAIL
must_fail negctl_checker_true 'the checker ACCEPTED the planted input' ci/arm/neg_control.sh changed_word 'words differ from the library' true
must_fail negctl_checker_false 'exited 1 without the expected diagnostic' ci/arm/neg_control.sh changed_word 'words differ from the library' false
must_fail negctl_label_as_command 'exited 127 without the expected diagnostic' ci/arm/neg_control.sh changed_word 'words differ from the library' changed_word
must_fail negctl_wrong_diagnostic 'exited 1 without the expected diagnostic /missing' ci/arm/neg_control.sh missing_listing 'missing \[' sh -c 'echo "FAIL: something else"; exit 1'
must_pass negctl_expected_diagnostic ci/arm/neg_control.sh missing_listing 'missing \[' sh -c "echo \"FAIL: listings differ from the manifest: missing ['x.raw.s'], extra []\"; exit 1"

# --- full-regeneration decision (ci/model_deps_changed.sh: "true" unless a verified commit matches) ---
is_true() { [ "$("$@" 2>/dev/null)" = true ]; }   # passes iff the decision is a full regeneration
# full_because DIAG CMD...: passes iff the decision is a full regeneration for the reason DIAG
full_because() { local d=$1 r; shift; r=$("$@" 2> "$w/deps_err"); [ "$r" = true ] && grep -Eq -- "$d" "$w/deps_err" && return; echo "decision: $r"; cat "$w/deps_err"; return 1; }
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
# verified-commit list (--verified, the output of ci/model_markers.py): malformed lines are ignored
printf 'refs/heads/ci-results/model-full-ok-%s\n%s\n' "$H" "${H:0:12}" > "$w/verified_bad"
must_pass deps_verified_malformed_is_full is_true ci/model_deps_changed.sh --verified "$w/verified_bad"
must_pass deps_verified_unreadable_is_full is_true ci/model_deps_changed.sh --verified "$w/nonexistent"
printf '%s\n' "$H" > "$w/verified_ok"
must_pass deps_verified_valid_is_false bash -c "[ \"\$(ci/model_deps_changed.sh --verified $w/verified_ok 2>/dev/null)\" = false ]"
# markers from workflow-run artifacts (ci/model_markers.py against a local mock of the Actions API,
# ci/gate_fixtures/mock_actions_api.py): any API error fails; every mismatch is ignored, so the
# decision is a full regeneration
markers() {  # markers SCENARIO: run ci/model_markers.py against the mock serving SCENARIO
  local pf="$w/port.$1" pid st; rm -f "$pf"
  python3 ci/gate_fixtures/mock_actions_api.py "$1" "$pf" "$H" & pid=$!
  for _ in $(seq 50); do [ -s "$pf" ] && break; sleep 0.1; done
  [ -s "$pf" ] || { kill "$pid"; echo "mock API did not start"; return 1; }
  env GITHUB_API_URL="http://127.0.0.1:$(cat "$pf")" GITHUB_REPOSITORY=o/r GITHUB_TOKEN=fixture python3 ci/model_markers.py; st=$?
  kill "$pid" 2>/dev/null; wait "$pid" 2>/dev/null; return $st; }
marker_ignored() {  # marker_ignored SCENARIO REASON: exit 0, no verified commit, REASON reported, decision full
  markers "$1" > "$w/mk.out" 2> "$w/mk.err" || { cat "$w/mk.err"; return 1; }
  [ ! -s "$w/mk.out" ] && grep -Eq -- "$2" "$w/mk.err" || { cat "$w/mk.out" "$w/mk.err"; return 1; }
  full_because 'no verified commit has the same model dependencies|no verified commit given' ci/model_deps_changed.sh --verified "$w/mk.out"; }
must_pass markers_valid_is_false bash -c "$(declare -f markers); w='$w' H='$H' markers valid > '$w/mk1' && [ \"\$(cat '$w/mk1')\" = '$H' ] && [ \"\$(ci/model_deps_changed.sh --verified '$w/mk1' 2>/dev/null)\" = false ]"
must_pass markers_paginated_found bash -c "$(declare -f markers); w='$w' H='$H' markers paginated > '$w/mk2' && [ \"\$(cat '$w/mk2')\" = '$H' ]"
must_pass markers_empty_is_full marker_ignored empty '0 verified commit\(s\) from 0 artifact'
must_pass markers_name_sha_mismatch_ignored marker_ignored name_sha_mismatch "name sha differs from the run's head_sha"
must_pass markers_other_workflow_ignored marker_ignored other_workflow "ran '.github/workflows/evil.yml'"
must_pass markers_pull_request_ignored marker_ignored pull_request "triggered by 'pull_request', not push"
must_pass markers_fork_ignored marker_ignored fork 'is from a fork'
must_pass markers_expired_ignored marker_ignored expired 'ignoring artifact model-full-ok-[0-9a-f]+: expired'
must_fail markers_api_error 'HTTP Error 500' markers server_error
must_fail markers_not_json 'not JSON' markers not_json
must_fail markers_short_pages 'pagination stopped at 1 of 2 artifacts' markers short_pages
must_fail markers_no_token 'GITHUB_TOKEN empty' env GITHUB_REPOSITORY=o/r GITHUB_TOKEN= python3 ci/model_markers.py
# round 5 (B16): the dependency list must not be shortened by a helper that prints part of it.
SORTREAL=$(command -v sort); WCREAL=$(command -v wc)
mkdir -p "$w/bin5" "$w/bin6" "$w/bin7" "$w/bin8" "$w/bin9"
# a dependency query that prints part of its list, then fails
printf '#!/bin/bash\nif [[ "$*" == *"--list CosimExt"* ]]; then %s "$@" | head -n 3; exit 3; fi\nexec %s "$@"\n' "$PYREAL" "$PYREAL" > "$w/bin5/python3"; chmod +x "$w/bin5/python3"
must_pass deps_query_partial_then_fails full_because 'dependency query for CosimExt failed \(exit 3\)' env PATH="$w/bin5:$PATH" ci/model_deps_changed.sh "$H"
# the line count: a wc that prints a partial count and fails, and one that truncates with exit 0
printf '#!/bin/bash\necho 1\nexit 3\n' > "$w/bin6/wc"; chmod +x "$w/bin6/wc"
must_pass deps_count_partial_then_fails full_because 'cannot count the dependency list \(exit 3\)' env PATH="$w/bin6:$PATH" ci/model_deps_changed.sh "$H"
printf '#!/bin/bash\nhead -n 10 | %s "$@"\n' "$WCREAL" > "$w/bin7/wc"; chmod +x "$w/bin7/wc"
must_pass deps_count_truncated_exit0 full_because "dependency list has '10' lines, [0-9]+ recorded" env PATH="$w/bin7:$PATH" ci/model_deps_changed.sh "$H"
# the round-5 reproduction: a verified commit whose ONLY model-dependency difference from HEAD is a
# committed digest (as with the stale fadd_4s digest of 2f7eb54 -> ac7a8df). A sort that prints the
# first ten paths and exits 3, or exits 0, must not hide it (the list is no longer sorted at all).
# The synthetic commit lives in a scratch object directory, so the repository is not touched.
OBJ=$(cd "$(git rev-parse --git-path objects)" && pwd)
gx() { env GIT_OBJECT_DIRECTORY="$w/obj" GIT_ALTERNATE_OBJECT_DIRECTORIES="$OBJ" GIT_INDEX_FILE="$w/idx" \
  GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=fixture@invalid GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=fixture@invalid "$@"; }
mkdir -p "$w/obj"
git show HEAD:tests/fp_cosim/digests.txt | sed '$s/[0-9a-f]$/x/' > "$w/digests_stale.txt"
gx git read-tree HEAD && gx git update-index --cacheinfo "100644,$(gx git hash-object -w "$w/digests_stale.txt"),tests/fp_cosim/digests.txt" \
  && S=$(gx git commit-tree "$(gx git write-tree)" -p HEAD -m "fixture: stale digest") || { echo "fixture setup failed: stale-digest commit"; bad=1; S=none; }
printf '#!/bin/bash\n%s "$@" | head -n 10; exit 3\n' "$SORTREAL" > "$w/bin8/sort"; chmod +x "$w/bin8/sort"
printf '#!/bin/bash\n%s "$@" | head -n 10\n' "$SORTREAL" > "$w/bin9/sort"; chmod +x "$w/bin9/sort"
must_pass deps_stale_digest_is_full full_because "model deps changed since verified $S: tests/fp_cosim/digests.txt" gx ci/model_deps_changed.sh "$S"
must_pass deps_stale_digest_partial_sort_fails full_because "model deps changed since verified $S: tests/fp_cosim/digests.txt" gx env PATH="$w/bin8:$PATH" ci/model_deps_changed.sh "$S"
must_pass deps_stale_digest_partial_sort_exit0 full_because "model deps changed since verified $S: tests/fp_cosim/digests.txt" gx env PATH="$w/bin9:$PATH" ci/model_deps_changed.sh "$S"
# job enumeration (ci/check_model_binding.sh): a failing or shortened chunk query must fail the gate
# before any chunk runs (the enumeration is checked against independently computed counts)
printf '#!/bin/bash\nexit 1\n' > "$w/bin2/seq"; chmod +x "$w/bin2/seq"
must_fail binding_seq_fails 'chunk enumeration failed for fp ' env PATH="$w/bin2:$PATH" ci/check_model_binding.sh --full 9 12
printf '#!/bin/bash\n%s "$@" | head -n -1\n' "$SEQREAL" > "$w/bin3/seq"; chmod +x "$w/bin3/seq"
must_fail binding_seq_shortened '7 chunks enumerated, 8 expected for shard 9 of 12' env PATH="$w/bin3:$PATH" ci/check_model_binding.sh --full 9 12
# round 5: the right COUNT with the wrong members (chunk 57 replaced by a second 45) must also fail
mkdir -p "$w/bin10"; printf '#!/bin/bash\n%s "$@" | sed "s/^57$/45/"\n' "$SEQREAL" > "$w/bin10/seq"; chmod +x "$w/bin10/seq"
must_fail binding_seq_duplicate_and_drop "chunks '9 21 33 45 45 69 81 93' enumerated, '9 21 33 45 57 69 81 93' expected" env PATH="$w/bin10:$PATH" ci/check_model_binding.sh --full 9 12
printf '#!/bin/bash\n[[ "$*" == *hashlib* ]] && { echo 0; exit 0; }\nexec %s "$@"\n' "$PYREAL" > "$w/bin3/python3"; chmod +x "$w/bin3/python3"
must_fail binding_sample_shortened "sample '0' lacks chunk 0 or the last chunk" env PATH="$w/bin3:$PATH" ci/check_model_binding.sh
printf 'import A.B\n  C.D -- c\n/- E.F -/ import\n  G\ndef x := 1\nimport H\n' > "$w/m.lean"
printf 'import\nLean\nimport\nFPLean.Trusted.ISAExt\n' > "$w/m3.lean"
must_pass model_hash_bare_newline_import python3 -c "
import importlib.util, sys
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
sys.exit(0 if m.imports('$w/m3.lean') == ['Lean', 'FPLean.Trusted.ISAExt'] else 1)"
printf 'import \xc2\xabFoo\xc2\xbb\n' > "$w/m4.lean"
must_fail model_hash_guillemet_import "guillemet token '«' in the import header" python3 -c "
import importlib.util
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
m.imports('$w/m4.lean')"
must_pass model_hash_multiline_import python3 -c "
import importlib.util, sys
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
got = m.imports('$w/m.lean'); sys.exit(0 if {'A.B', 'C.D', 'G'} <= set(got) and 'E.F' not in got else 1)"
printf 'import A\n/- open\n' > "$w/m2.lean"
must_fail model_hash_unterminated_comment 'unterminated block comment' python3 -c "
import importlib.util
s = importlib.util.spec_from_file_location('mh', 'ci/model_hash.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
m.imports('$w/m2.lean')"

# --- approved-statement comparator (ci/check_approved.sh, decision 13) ---
# A scratch bare "remote" borrowing this repository's objects; synthetic ref commits live in a scratch
# object directory (gx2), so neither the repository nor its refs keep anything.
git init -q --bare "$w/apr.git" && printf '%s\n%s\n' "$OBJ" "$w/obj2" > "$w/apr.git/objects/info/alternates"
mkdir -p "$w/obj2" "$w/bin11"
gx2() { env GIT_OBJECT_DIRECTORY="$w/obj2" GIT_ALTERNATE_OBJECT_DIRECTORIES="$OBJ" GIT_INDEX_FILE="$w/idx2" \
  GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=fixture@invalid GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=fixture@invalid "$@"; }
synth() {  # synth PATH CONTENTFILE [PATH CONTENTFILE...]: a commit = HEAD's tree with those files replaced
  gx2 git read-tree HEAD || return 1
  while [ $# -ge 2 ]; do gx2 git update-index --add --cacheinfo "100644,$(gx2 git hash-object -w "$2"),$1" || return 1; shift 2; done
  gx2 git commit-tree "$(gx2 git write-tree)" -p HEAD -m "fixture ref"; }
setref() { git --git-dir="$w/apr.git" update-ref refs/heads/approved/cp2 "$1" 2>/dev/null \
  || GIT_OBJECT_DIRECTORY="$w/obj2" GIT_ALTERNATE_OBJECT_DIRECTORIES="$OBJ" git --git-dir="$w/apr.git" update-ref refs/heads/approved/cp2 "$1"; }
apr() { gx2 env APPROVED_REMOTE="$w/apr.git" ci/check_approved.sh; }
must_fail approved_ref_missing 'ref refs/heads/approved/cp2 does not exist' apr
must_fail approved_remote_unreachable 'cannot list refs/heads/approved/cp2' gx2 env APPROVED_REMOTE="$w/nonexistent.git" ci/check_approved.sh
setref "$(git rev-parse HEAD)"
must_pass approved_ref_equals_head apr
GITREAL=$(command -v git)
printf '#!/bin/bash\n[ "$1" = fetch ] && { echo "fatal: planted fetch failure" >&2; exit 128; }\nexec %s "$@"\n' "$GITREAL" > "$w/bin11/git"; chmod +x "$w/bin11/git"
must_fail approved_fetch_fails 'fetch of refs/heads/approved/cp2 from .* failed \(exit 128\)' env PATH="$w/bin11:$PATH" bash -c "$(declare -f gx2 apr); w='$w' OBJ='$OBJ' apr"
# an approved file that differs between the ref and HEAD (here: the ref's copy differs)
git show HEAD:lean/FPLean/Bridge/SpecFAdd32.lean | sed '$a -- changed' > "$w/fadd.lean"
R1=$(synth lean/FPLean/Bridge/SpecFAdd32.lean "$w/fadd.lean") && setref "$R1" || { echo "fixture setup failed: changed-file ref"; bad=1; }
must_fail approved_file_changed 'lean/FPLean/Bridge/SpecFAdd32.lean differs from the approved ref' apr
# a manifest shrunk at HEAD: the ref lists one more file than HEAD (and that file differs at the ref),
# so the ref's list is the one used, and the drop itself is reported
{ git show HEAD:ci/approved_statements.txt; echo 'file lean/FPLean/Spikes/VSum/Spec.lean'; } > "$w/man.txt"
git show HEAD:lean/FPLean/Spikes/VSum/Spec.lean | sed '$a -- changed' > "$w/vsum.lean"
R2=$(synth ci/approved_statements.txt "$w/man.txt" lean/FPLean/Spikes/VSum/Spec.lean "$w/vsum.lean") && setref "$R2" || { echo "fixture setup failed: shrunk-manifest ref"; bad=1; }
must_fail approved_manifest_shrunk_at_head 'drops entries of the approved ref' apr
must_fail approved_list_read_from_ref 'lean/FPLean/Spikes/VSum/Spec.lean differs from the approved ref' apr
# a listed theorem's recorded type differs
t1=$(awk '$1 == "theorem" { print $2; exit }' ci/approved_statements.txt)
awk -v t="$t1" '$2 == t { $1 = "0000000000000000000000000000000000000000000000000000000000000000"; print $1 "  " $2; next } { print }' ci/required_types.sha256 > "$w/types.txt"
R3=$(synth ci/required_types.sha256 "$w/types.txt") && setref "$R3" || { echo "fixture setup failed: types ref"; bad=1; }
must_fail approved_theorem_type_changed "theorem $t1: recorded type differs" apr

# --- pinned code literal (tools/checks/pinned_code.py: `pinnedCode` in Lean against the wheel manifest) ---
PC=lean/FPLean/Kernels/TorchSum/Proofs/SVE128/PinnedCode.lean; PCK="python3 tools/checks/pinned_code.py"
pmut() { sed "$1" "$PC" > "$w/pc.lean"; cmp -s "$PC" "$w/pc.lean" && { echo "fixture setup failed: $1"; bad=1; }; }
must_pass pinned_code_as_recorded $PCK
pmut '0,/0x9f#8/s//0x9e#8/';      must_fail pinned_code_one_byte 'pinnedCode byte 0x0 \(address 0x33dc3b0\) is 9e, listing 9f' $PCK "$w/pc.lean"
pmut '0,/0x9f#8, /s///';         must_fail pinned_code_one_byte_short 'pinnedCode has 1475 bytes, manifest range 1476' $PCK "$w/pc.lean"
pmut 's/^end /def pinnedCode2 := pinnedCode\nend /'; must_fail pinned_code_second_def 'not of the expected form' $PCK "$w/pc.lean"
# the Phase 2 reviews' example: Lean reads 0x9e first, a regex comment stripper reads 0x9f
pmut '0,/^  \[0x9f#8, /s||  [\n-- /-\n0x9e#8, /- /- -/\n0x9f#8,\n-- -/\n|'; must_fail pinned_code_nested_comment 'comment token after `def pinnedCode`' $PCK "$w/pc.lean"
# the same trick before the definition, and any other change outside the list
pmut 's|^/-- The function.s bytes|/- /- -/ -/\n&|'; must_fail pinned_code_not_canonical 'not the canonical rendering of the listing' $PCK "$w/pc.lean"

# --- headline theorem types (ci/check_required_types.sh; needs the axiom audit's output) ---
TY=.lake/work/audit/required_types.txt
if [ -s "$TY" ]; then
  must_pass types_as_recorded ci/check_required_types.sh "$TY"
  # a headline theorem replaced by a weaker one of the same name (its type becomes `True`)
  awk -F'\t' 'NR == 1 { print $1 "\tTrue"; next } { print }' "$TY" > "$w/types.txt"
  must_fail types_weakened '^required types: FAIL \(lines' ci/check_required_types.sh "$w/types.txt"
  sed '$d' "$TY" > "$w/types2.txt"; must_fail types_missing_one '^required types: FAIL \([0-9]+ types for [0-9]+ required' ci/check_required_types.sh "$w/types2.txt"
else echo "FIXTURE SETUP: $TY missing (run the axiom audit first)"; bad=1; fi

[ $bad = 0 ] && echo "gate fixtures: all fail as required" || echo "gate fixtures: FAILED"
exit $bad
