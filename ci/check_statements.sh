#!/usr/bin/env bash
# Statement-file gate. Every Lean file under lean/ whose first line is a `-- STATUS:` header (a
# statement file: APPROVED, PARTLY APPROVED, EVIDENCE, SUPERSEDED or PROPOSED) must be listed in ci/statements.sha256 with its current
# sha256, and every listed file must exist. So must every trusted definition file
# lean/FPLean/Trusted/*.lean (not Trusted/Proofs), the code-pinning files Spikes/*/Atoms.lean and Spikes/SveTail/Chain.lean, and the
# audit's ci/approved_axioms.txt, ci/audit_required.txt and ci/required_types.sha256, and the files listed in
# ci/pinned_files.txt (definitions headline statements depend on; the audit checks the list is complete),
# and the external pins (lean-toolchain, lake-manifest.json, the wheel pin ci/arm/install_torch.sh, the
# wheel bytes manifest, and the vendor gitlink, recorded as its commit id). It is a tripwire, not a comparator: --update can regenerate the record, so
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
# Since round 4 also every file of ci/pinned_files.txt (definitions headline statements depend on).
missing=$({ find lean -name 'Spec*.lean'; find lean -name 'T1*.lean'; ls lean/FPLean/Trusted/*.lean
  grep -v '^#' ci/pinned_files.txt | grep .; } | sort -u \
  | grep -vxF -f <(grep -v '^#' ci/header_exempt.txt | grep .) \
  | while read -r f; do head -1 "$f" | grep -q '^-- STATUS:' || echo "$f"; done)
if [ -n "$missing" ]; then echo "$missing"; echo "statements: FAIL (statement-shaped files above lack a '-- STATUS:' first line)"; exit 1; fi
# Checkpoint 1 (reports/decisions/2026-12-22-checkpoint1.md): a STATUS header must be exactly one of
# these five forms, and every APPROVED or PARTLY APPROVED file must be compared by
# ci/approved_statements.txt (`file` line). The manifest may also compare a file that does not claim
# approval (a dependency of approved statements whose own status is open); it is reported.
hdr_ok='^-- STATUS: (APPROVED \(CP1, reports/decisions/2026-12-22-checkpoint1\.md\)|PARTLY APPROVED \(CP1; approved declarations in ci/approved_statements\.txt\)|EVIDENCE \(not an approved statement\)|SUPERSEDED \(by [^()]+\)|PROPOSED \(not approved\))$'
bad_hdr=$(grep -rlm1 --include='*.lean' -e '^-- STATUS:' lean | while read -r f; do
  h=$(head -1 "$f"); [[ "$h" == "-- STATUS:"* ]] || continue
  grep -Eq "$hdr_ok" <<< "$h" || echo "$f: $h"; done)
if [ -n "$bad_hdr" ]; then echo "$bad_hdr"; echo "statements: FAIL (STATUS header not one of the five accepted forms)"; exit 1; fi
[ -s ci/approved_statements.txt ] || { echo "statements: FAIL (ci/approved_statements.txt missing or empty)"; exit 1; }
claims=$(grep -rlm1 --include='*.lean' -e '^-- STATUS: \(PARTLY \)\{0,1\}APPROVED' lean | while read -r f; do
  head -1 "$f" | grep -Eq '^-- STATUS: (PARTLY )?APPROVED' && echo "$f"; done | sort)
compared=$(awk '$1 == "file" { print $2 }' ci/approved_statements.txt | sort)
for f in $compared; do [ -f "$f" ] || { echo "statements: FAIL (approved_statements.txt names missing file $f)"; exit 1; }; done
unlisted=$(comm -23 <(echo "$claims") <(echo "$compared"))
[ -z "$unlisted" ] || { echo "$unlisted"; echo "statements: FAIL (files above claim approval but are not in ci/approved_statements.txt)"; exit 1; }
comm -13 <(echo "$claims") <(echo "$compared") | while read -r f; do
  [ -n "$f" ] && echo "statements: note: $f is compared as a dependency of approved statements ($(head -1 "$f"))"; done
list() { { { grep -rlm1 --include='*.lean' -e '^-- STATUS:' lean | while read -r f; do
    head -1 "$f" | grep -q '^-- STATUS:' && echo "$f"; done
  ls lean/FPLean/Trusted/*.lean lean/FPLean/Spikes/*/Atoms.lean lean/FPLean/Spikes/SveTail/Chain.lean ci/approved_axioms.txt ci/audit_required.txt ci/required_types.sha256 ci/pinned_files.txt ci/header_exempt.txt ci/approved_statements.txt
  grep -v '^#' ci/pinned_files.txt | grep .
  # external pins that give the statements their meaning (round 4, N5): toolchain, Lake manifest (pins
  # Mathlib), the wheel pin and the wheel bytes manifest
  ls lean-toolchain lake-manifest.json ci/arm/install_torch.sh kernels/torch_sum/wheel/bytes.sha256
  } | sort -u | xargs sha256sum
  # and the pinned AlphaProof Code commit (the vendor gitlink in the index; no gitlink, no line: fails)
  git ls-files -s vendor/code-verification | awk '$1 == "160000" { print $2 "  vendor/code-verification@gitlink" }'
  } | sort -k2; }
if [ "${1:-}" = "--update" ]; then list > ci/statements.sha256; echo "updated: $(wc -l < ci/statements.sha256) statement files"; exit 0; fi
if diff <(sort -k2 ci/statements.sha256) <(list); then
  echo "statements: $(wc -l < ci/statements.sha256) files, all recorded"
else
  echo "statements: FAIL (lines '<' recorded, '>' current; run ci/check_statements.sh --update and review)"; exit 1
fi
