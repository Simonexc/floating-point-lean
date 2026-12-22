#!/usr/bin/env bash
# Decides whether CI must run the FULL model-binding regeneration (ci/check_model_binding.sh --full).
# Usage: ci/model_deps_changed.sh [VERIFIED_COMMIT...]
#        ci/model_deps_changed.sh --markers FILE   (FILE: `git ls-remote --heads origin
#                                                  'ci-results/model-full-ok-*'` output)
# VERIFIED_COMMITs are commits whose full regeneration PASSED in CI. In CI they come from the marker
# branches ci-results/model-full-ok-<sha>, which the workflow's model-full-mark job pushes (with the
# workflow's GITHUB_TOKEN, contents: write) only after all 12 shards passed. Anyone with push access to
# the repository can also create such a branch; protecting the pattern is an owner decision
# (reports/phase1.md §7, decision 12). A marker is used only if its name's <sha> equals the commit it
# points to (round 4); others are ignored.
# Prints "false" only if some verified commit exists locally and no model dependency or committed
# expectation differs between it and HEAD; "true" otherwise. Fails closed: every dependency query,
# existence check and diff is checked on its own (no `x=$(…) || …` that could hide a failure), and
# any failure gives "true".
# The dependency list: every Lean source each model executable imports (ci/model_hash.py --list), the
# pinned vendor, toolchain and Lake files, the generators and corpora, every committed expectation, the
# binding scripts themselves, and the workflow file.
set -uo pipefail
cd "$(dirname "$0")/.."
full() { echo "true"; echo "model deps: $*; full regeneration" >&2; exit 0; }
tmp=$(mktemp) || full "mktemp failed"
trap 'rm -f "$tmp" "$tmp.q" "$tmp.n"' EXIT
# The list is built and read back with shell builtins only (round 5, B16: an unchecked
# `mapfile < <(sort -u …)` let a sort that printed part of the list and failed, or truncated it and
# exited 0, shorten the list and so hide a changed dependency). Duplicate paths are harmless to
# `git diff`, so nothing is sorted. `want` counts the entries as they are recorded; the list read
# back must have exactly that many entries, and so must `wc -l` of the recorded file.
want=0
for r in CosimExt ProgCosim TorchSumModel; do
  python3 ci/model_hash.py --list "$r" > "$tmp.q"; st=$?
  [ "$st" = 0 ] || full "dependency query for $r failed (exit $st)"
  [ -s "$tmp.q" ] || full "dependency query for $r returned nothing"
  mapfile -t q < "$tmp.q" || full "cannot read the dependency query for $r"
  [ "${#q[@]}" -gt 0 ] || full "dependency query for $r returned no entries"
  printf '%s\n' "${q[@]}" >> "$tmp" || full "cannot record the dependency list"
  want=$(( want + ${#q[@]} ))
done
fixed=(vendor/code-verification lean-toolchain lake-manifest.json lakefile.toml
  tests/fp_cosim/params.sh tests/fp_cosim/gen.c tests/fp_cosim/pgen.c tests/fp_cosim/progs.txt
  tests/fp_cosim/digests.txt tests/fp_cosim/prog_digests.txt tests/conformance/gen_sum_cases.py
  tests/conformance/model_digests.txt tests/conformance/model_neonWheel.txt.gz
  ci/check_model_binding.sh ci/model_hash.py ci/model_deps_changed.sh .github/workflows/ci.yml)
printf '%s\n' "${fixed[@]}" >> "$tmp" || full "cannot record the dependency list"
want=$(( want + ${#fixed[@]} ))
mapfile -t files < "$tmp" || full "cannot read the dependency list back"
[ "${#files[@]}" = "$want" ] || full "dependency list read back has ${#files[@]} entries, $want recorded"
wc -l < "$tmp" > "$tmp.n"; st=$?
[ "$st" = 0 ] || full "cannot count the dependency list (exit $st)"
read -r lines < "$tmp.n" || full "cannot read the dependency count"
[[ "$lines" =~ ^[0-9]+$ && "$lines" = "$want" ]] \
  || full "dependency list has '$lines' lines, $want recorded"
for f in "${files[@]}"; do [ -n "$f" ] && [ -e "$f" ] || full "dependency '$f' does not exist"; done
verified=()
if [ "${1:-}" = "--markers" ]; then
  [ -r "${2:-}" ] || full "marker list '${2:-}' unreadable"
  while read -r target ref; do
    suffix=${ref#refs/heads/ci-results/model-full-ok-}
    if [[ "$ref" == refs/heads/ci-results/model-full-ok-* && "$suffix" =~ ^[0-9a-f]{40}$ && "$target" == "$suffix" ]]; then
      verified+=("$target")
    else echo "model deps: ignoring marker '$ref' -> '$target' (name and target differ, or malformed)" >&2; fi
  done < "$2"
else verified=("$@"); fi
[ "${#verified[@]}" -gt 0 ] || full "no verified commit given"
for base in "${verified[@]}"; do
  [[ "$base" =~ ^[0-9a-f]{40}$ ]] || { echo "model deps: ignoring malformed commit '$base'" >&2; continue; }
  git cat-file -e "$base^{commit}" 2>/dev/null || { echo "model deps: $base not in the history" >&2; continue; }
  git diff --name-only "$base" HEAD -- "${files[@]}" > "$tmp.q"; st=$?
  if [ "$st" != 0 ]; then echo "model deps: git diff against $base failed (exit $st)" >&2; continue; fi
  if [ ! -s "$tmp.q" ]; then echo "false"; echo "model deps unchanged since verified $base" >&2; exit 0; fi
  echo "model deps changed since verified $base: $(tr '\n' ' ' < "$tmp.q")" >&2
done
full "no verified commit has the same model dependencies"
