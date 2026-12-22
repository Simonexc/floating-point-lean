#!/usr/bin/env bash
# Runs ci/ApprovedDeclsCheck.lean (every compared file of ci/approved_statements.txt holds only approved
# declarations) and its negative fixtures. Its build outputs are deleted before every run, so the check
# always re-elaborates (lake does not track the manifest or APPROVED_MANIFEST). Needs `lake build` first.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
check() { rm -rf .lake/build/lib/lean/ApprovedDeclsCheck* .lake/build/ir/ApprovedDeclsCheck*
  env "$@" lake build ApprovedDeclsCheck > "$w/out" 2>&1; }
bad=0
if check X=1 && grep -q 'approved-decls: .* every one approved or auxiliary' "$w/out"; then
  grep 'approved-decls:' "$w/out"
else cat "$w/out"; echo "approved-decls: FAIL"; bad=1; fi
# fixtures: each planted manifest must make the check fail with its diagnostic
fixture() {  # fixture NAME REGEX MANIFEST
  if check APPROVED_MANIFEST="$3"; then echo "FIXTURE NOT CAUGHT: $1"; cat "$w/out"; bad=1
  elif grep -Eq -- "$2" "$w/out"; then echo "fixture $1: fails as required"
  else echo "FIXTURE FAILED WITHOUT ITS DIAGNOSTIC /$2/: $1"; cat "$w/out"; bad=1; fi; }
{ cat ci/approved_statements.txt; echo 'file lean/FPLean/Kernels/TorchSum/SpecV2Binary.lean'; } > "$w/m1"
fixture mixed_file 'FPLean.TorchSum.V2.fpsrExcMask is defined in the compared file' "$w/m1"
{ cat ci/approved_statements.txt; echo 'decl FPLean.TorchSum.V2.noSuchDecl'; } > "$w/m2"
fixture missing_decl 'listed declaration FPLean.TorchSum.V2.noSuchDecl does not exist' "$w/m2"
{ cat ci/approved_statements.txt; echo 'decl FPLean.TorchSum.V2.fpsrExcMask'; } > "$w/m3"
fixture decl_outside_compared 'FPLean.TorchSum.V2.fpsrExcMask is defined in FPLean.Kernels.TorchSum.SpecV2Binary, not in a compared file' "$w/m3"
grep -v '^decl FPLean.TorchSum.V2_2.InfSignPost$' ci/approved_statements.txt > "$w/m4"
fixture unlisted_in_compared 'FPLean.TorchSum.V2_2.InfSignPost is defined in the compared file' "$w/m4"
# leave the real check's outputs in place
check X=1 > /dev/null
exit $bad
