#!/usr/bin/env bash
# One negative control (round 4, B14): NAME is a label only; CMD... is run, and the control holds iff
# CMD exits nonzero AND its output matches the expected failure diagnostic REGEX (grep -E). Anything
# else, including CMD succeeding, failing for another reason, or not existing, is reported as a FAIL.
# Usage: ci/arm/neg_control.sh NAME REGEX CMD...
# Exit 0 iff the control held (CMD rejected its input with the expected diagnostic).
set -uo pipefail
[ $# -ge 3 ] || { echo "usage: $0 NAME REGEX CMD..."; exit 2; }
name=$1; re=$2; shift 2
out=$("$@" 2>&1); st=$?
if [ "$st" = 0 ]; then echo "FAIL: control $name: the checker ACCEPTED the planted input"; exit 1; fi
if ! grep -qE -- "$re" <<< "$out"; then
  echo "FAIL: control $name: the checker exited $st without the expected diagnostic /$re/:"
  printf '%s\n' "$out" | tail -3; exit 1; fi
echo "control $name: rejected as required (exit $st, diagnostic /$re/)"
