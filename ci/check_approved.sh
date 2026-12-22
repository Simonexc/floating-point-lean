#!/usr/bin/env bash
# Approved-statement comparator (Checkpoint 1, decision 13; reports/decisions/2026-12-22-checkpoint1.md).
#
# The approved statements are fixed by an owner-controlled git ref, refs/heads/approved/cp1. Only the
# repository admin can create or move refs/heads/approved/** (ruleset "approved statements: owner
# only"); this VM's deploy key and CI's token cannot. This script:
#   1. fetches that ref from the remote (default `origin`); a missing ref or a failed fetch FAILS;
#   2. reads the list of compared files and theorems from the REF's copy of
#      ci/approved_statements.txt, never from HEAD, so an edit at HEAD cannot shrink the list;
#   3. fails if any listed file differs between the ref and HEAD (git blob ids), or is missing at
#      either, or if the ci/required_types.sha256 line of any listed theorem differs or is missing;
#   4. fails if HEAD's ci/approved_statements.txt drops any file/decl/theorem line of the ref's copy.
# Every step's status is checked; any error FAILS (exit 1). Exit 0 only if everything matches.
# The comparison is whole-file. Every compared file holds only approved declarations: the CI lean job
# checks that with ci/ApprovedDeclsCheck.lean (ci/approved_decls_check.sh), so a proposed declaration
# placed in a compared file fails there instead of being silently frozen here.
#
# CHANGING AN APPROVED STATEMENT from now on needs a NEW owner-created ref approved/cpN (and this
# script, or its APPROVED_REF setting in .github/workflows/ci.yml, pointed at it). An agent cannot do
# this: it can only propose the change and stop. See OPERATING_PLAN.md.
#
# Usage: ci/check_approved.sh            (environment: APPROVED_REMOTE, default origin;
#                                         APPROVED_REF, default refs/heads/approved/cp1)
set -uo pipefail
cd "$(dirname "$0")/.." || { echo "APPROVED FAIL: cannot enter the repository"; exit 1; }
remote=${APPROVED_REMOTE:-origin}
ref=${APPROVED_REF:-refs/heads/approved/cp1}
tmpref=refs/approved-check/current
# Under GitHub Actions every failure is also emitted as an ::error annotation, which is readable through
# the public check-runs API without a token (the job log is not).
note() { [ "${GITHUB_ACTIONS:-}" = true ] && echo "::error title=approved-statements::$*"; return 0; }
fail() { echo "APPROVED FAIL: $*"; note "$*"; exit 1; }
w=$(mktemp -d) || fail "mktemp failed"
trap 'git update-ref -d "$tmpref" 2>/dev/null; rm -rf "$w"' EXIT
git update-ref -d "$tmpref" 2>/dev/null

# 1. the ref
git ls-remote --exit-code "$remote" "$ref" > "$w/ls" 2> "$w/ls.err"; st=$?
if [ "$st" = 2 ]; then fail "ref $ref does not exist on $remote (the owner creates it; see OPERATING_PLAN.md)"; fi
[ "$st" = 0 ] || fail "cannot list $ref on $remote (git ls-remote exit $st): $(head -c 300 "$w/ls.err")"
depth=(); [ "$(git rev-parse --is-shallow-repository 2>/dev/null)" = true ] && depth=(--depth=1)   # CI checkouts are shallow
git fetch -q --no-tags "${depth[@]}" "$remote" "+$ref:$tmpref" 2> "$w/fetch.err"; st=$?
[ "$st" = 0 ] || fail "fetch of $ref from $remote failed (exit $st): $(head -c 300 "$w/fetch.err")"
R=$(git rev-parse --verify -q "$tmpref^{commit}") || fail "fetched $ref is not a commit"
H=$(git rev-parse --verify -q "HEAD^{commit}") || fail "HEAD is not a commit"
echo "approved ref $ref = $R; HEAD = $H"

# 2. the manifest, from the ref
git show "$R:ci/approved_statements.txt" > "$w/manifest" 2>/dev/null || fail "the ref has no ci/approved_statements.txt"
mapfile -t files < <(awk '$1 == "file" { print $2 }' "$w/manifest"); st=$?
[ "$st" = 0 ] || fail "cannot read the ref's manifest"
mapfile -t thms < <(awk '$1 == "theorem" { print $2 }' "$w/manifest")
nf=$(awk '$1 == "file"' "$w/manifest" | wc -l); nt=$(awk '$1 == "theorem"' "$w/manifest" | wc -l)
[ "${#files[@]}" -gt 0 ] && [ "${#files[@]}" = "$nf" ] || fail "the ref's manifest lists no files, or was misread (${#files[@]} of $nf)"
[ "${#thms[@]}" = "$nt" ] || fail "the ref's manifest theorems misread (${#thms[@]} of $nt)"

bad=0
# 3. files, by blob id
for f in "${files[@]}"; do
  a=$(git rev-parse --verify -q "$R:$f") || { echo "APPROVED FAIL: $f missing at the ref"; bad=1; continue; }
  b=$(git rev-parse --verify -q "$H:$f") || { echo "APPROVED FAIL: $f missing at HEAD"; bad=1; continue; }
  if [ "$a" = "$b" ]; then echo "approved file unchanged: $f"
  else echo "APPROVED FAIL: $f differs from the approved ref (changing an approved statement needs a new owner-created approved/cpN ref)"; bad=1; fi
done
# 3b. recorded types of the listed theorems
git show "$R:ci/required_types.sha256" > "$w/types.ref" 2>/dev/null || fail "the ref has no ci/required_types.sha256"
git show "$H:ci/required_types.sha256" > "$w/types.head" 2>/dev/null || fail "HEAD has no ci/required_types.sha256"
for t in "${thms[@]}"; do
  a=$(awk -v t="$t" '$2 == t' "$w/types.ref"); b=$(awk -v t="$t" '$2 == t' "$w/types.head")
  [ -n "$a" ] && [ "$(wc -l <<< "$a")" = 1 ] || { echo "APPROVED FAIL: theorem $t has no single recorded type at the ref"; bad=1; continue; }
  [ "$a" = "$b" ] || { echo "APPROVED FAIL: theorem $t: recorded type differs from the approved ref"; bad=1; continue; }
done
# 4. HEAD's manifest must not drop anything
git show "$H:ci/approved_statements.txt" > "$w/manifest.head" 2>/dev/null || fail "HEAD has no ci/approved_statements.txt"
dropped=$(comm -23 <(awk '$1 ~ /^(file|decl|theorem)$/ { print $1, $2 }' "$w/manifest" | sort -u) \
                   <(awk '$1 ~ /^(file|decl|theorem)$/ { print $1, $2 }' "$w/manifest.head" | sort -u)); st=$?
[ "$st" = 0 ] || fail "cannot compare the manifests"
if [ -n "$dropped" ]; then echo "APPROVED FAIL: HEAD's ci/approved_statements.txt drops entries of the approved ref:"; echo "$dropped"; bad=1; fi

[ "$bad" = 0 ] || { echo "approved statements: FAIL"; note "approved statements differ from the approved ref (see the job log)"; exit 1; }
echo "approved statements: ${#files[@]} files and ${#thms[@]} theorem types equal the approved ref $ref"
