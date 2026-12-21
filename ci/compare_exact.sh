#!/usr/bin/env bash
# Exact comparison of two result streams (B5: no awk numeric comparison of hex strings).
# Usage: ci/compare_exact.sh EXPECTED ACTUAL N REGEX [MISMATCH_OUT]
#   - both files must have exactly N lines, every line matching the extended REGEX in full;
#   - the files must be byte-identical (cmp).
# On failure prints up to 50 differing lines (line number, expected, actual) and exits 1.
set -uo pipefail
exp=$1 act=$2 n=$3 re=$4 mm=${5:-/dev/null}
rc=0
for f in "$exp" "$act"; do
  [ -f "$f" ] || { echo "FAIL: $f missing"; exit 1; }
  c=$(wc -l < "$f"); [ "$c" = "$n" ] || { echo "FAIL: $f has $c lines, expected $n"; rc=1; }
  # every byte accounted for: the last line ends in a newline, and no line deviates from REGEX
  [ -z "$(tail -c1 "$f")" ] || { echo "FAIL: $f does not end in a newline"; rc=1; }
  b=$(grep -cvE "^($re)\$" "$f"); [ "$b" = 0 ] || { echo "FAIL: $f has $b malformed lines"; rc=1; }
done
if ! cmp -s "$exp" "$act"; then
  rc=1
  diff <(nl -ba -w1 -s' ' "$exp") <(nl -ba -w1 -s' ' "$act") | grep '^[<>]' > "$mm" || true
  echo "FAIL: $exp and $act differ ($(diff "$exp" "$act" | grep -c '^<') lines of $exp changed or missing)"
  diff <(nl -ba -w1 -s' ' "$exp") <(nl -ba -w1 -s' ' "$act") | grep '^[<>]' | head -50
fi
[ $rc = 0 ] && echo "exact: $n records identical"
exit $rc
