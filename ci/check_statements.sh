#!/usr/bin/env bash
# Statement-file gate. Every Lean file under lean/ whose first line is a `-- STATUS:` header (a
# statement file: PROPOSED or APPROVED) must be listed in ci/statements.sha256 with its current
# sha256, and every listed file must exist. So must every trusted definition file
# lean/FPLean/Trusted/*.lean (not Trusted/Proofs), the code-pinning files Spikes/*/Atoms.lean and Spikes/SveTail/Chain.lean, and the
# audit's ci/approved_axioms.txt, ci/audit_required.txt and ci/required_types.sha256, and the files listed in
# ci/pinned_files.txt (definitions headline statements depend on; the audit checks the list is complete). It is a tripwire, not a comparator: --update can regenerate the record, so
# the protection is that the change is visible in review. A change to any statement is therefore an explicit,
# reviewable edit of ci/statements.sha256 in the same commit (regenerate with --update).
# This is a stand-in until statements are approved; then approved statements are additionally checked
# with a comparator against the proofs (OPERATING_PLAN.md section 2).
set -euo pipefail
cd "$(dirname "$0")/.."
# Every statement-shaped file must carry the header (round-2 N-2, narrowed in round 3): every
# Spec*.lean and T1*.lean anywhere, and every trusted definition file Trusted/*.lean. The only
# exceptions are the proof files named in ci/header_exempt.txt (proof files whose names happen to start
# with "Spec", e.g. Proofs/Special*.lean); their helper definitions are not used by any headline
# statement, which the axiom audit checks.
missing=$({ find lean -name 'Spec*.lean'; find lean -name 'T1*.lean'; ls lean/FPLean/Trusted/*.lean; } | sort -u \
  | grep -vxF -f <(grep -v '^#' ci/header_exempt.txt | grep .) \
  | while read -r f; do head -1 "$f" | grep -q '^-- STATUS:' || echo "$f"; done)
if [ -n "$missing" ]; then echo "$missing"; echo "statements: FAIL (statement-shaped files above lack a '-- STATUS:' first line)"; exit 1; fi
list() { { grep -rlm1 --include='*.lean' -e '^-- STATUS:' lean | while read -r f; do
    head -1 "$f" | grep -q '^-- STATUS:' && echo "$f"; done
  ls lean/FPLean/Trusted/*.lean lean/FPLean/Spikes/*/Atoms.lean lean/FPLean/Spikes/SveTail/Chain.lean ci/approved_axioms.txt ci/audit_required.txt ci/required_types.sha256 ci/pinned_files.txt ci/header_exempt.txt
  grep -v '^#' ci/pinned_files.txt | grep .; } | sort -u | xargs sha256sum | sort -k2; }
if [ "${1:-}" = "--update" ]; then list > ci/statements.sha256; echo "updated: $(wc -l < ci/statements.sha256) statement files"; exit 0; fi
if diff <(sort -k2 ci/statements.sha256) <(list); then
  echo "statements: $(wc -l < ci/statements.sha256) files, all recorded"
else
  echo "statements: FAIL (lines '<' recorded, '>' current; run ci/check_statements.sh --update and review)"; exit 1
fi
