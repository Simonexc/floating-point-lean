#!/usr/bin/env bash
# Pins the TYPE of every headline theorem in ci/audit_required.txt (round-2 review S6): the axiom
# audit writes each one's type, printed with pp.all, to .lake/work/audit/required_types.txt
# (`name<TAB>type`); this compares sha256(type) per name with ci/required_types.sha256. So a
# headline theorem cannot be replaced by one of the same name with a weaker statement. The types
# refer to definitions in STATUS-headed statement files, which ci/check_statements.sh pins.
# Usage: ci/check_required_types.sh [--update] [TYPES_FILE]
set -euo pipefail
cd "$(dirname "$0")/.."
upd=0; [ "${1:-}" = "--update" ] && { upd=1; shift; }
T=${1:-.lake/work/audit/required_types.txt}
[ -s "$T" ] || { echo "required types: FAIL ($T missing or empty; run the axiom audit first)"; exit 1; }
cur=$(while IFS=$'\t' read -r name ty; do
  printf '%s  %s\n' "$(printf '%s' "$ty" | sha256sum | cut -c1-64)" "$name"; done < "$T" | sort -k2)
want=$(grep -v '^#' ci/audit_required.txt | grep -c .)
have=$(printf '%s\n' "$cur" | grep -c .)
[ "$want" = "$have" ] || { echo "required types: FAIL ($have types for $want required theorems)"; exit 1; }
if [ $upd = 1 ]; then printf '%s\n' "$cur" > ci/required_types.sha256; echo "updated: $have required theorem types"; exit 0; fi
if diff <(sort -k2 ci/required_types.sha256) <(printf '%s\n' "$cur"); then
  echo "required types: $have headline theorems, all types as recorded"
else
  echo "required types: FAIL (lines '<' recorded, '>' current; review, then --update)"; exit 1
fi
