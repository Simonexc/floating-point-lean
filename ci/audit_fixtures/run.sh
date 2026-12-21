#!/usr/bin/env bash
# Every fixture must make the axiom audit fail, with a FAIL line naming the planted declaration.
set -uo pipefail
cd "$(dirname "$0")/../.."
lake build AxiomAuditLib >/dev/null || { echo "fixtures: cannot build AxiomAuditLib"; exit 1; }
rc=0
check() {  # check FILE EXPECTED-REGEX
  local out; out=$(lake env lean "$1" 2>&1); local st=$?
  if [ $st -ne 0 ] && grep -qE "$2" <<<"$out"; then echo "fixture $1: fails as required"
  else echo "fixture $1: DID NOT FAIL as required (exit $st)"; echo "$out" | head -20; rc=1; fi
}
check ci/audit_fixtures/PrivateTheorem.lean 'FAIL .*hidden.* uses \[sorryAx\]'
check ci/audit_fixtures/ProofNamed.lean     'FAIL FPLean.AuditFixture.proof_42 .* uses \[sorryAx\]'
check ci/audit_fixtures/AxiomDecl.lean      'FAIL unapproved declared axiom FPLean.AuditFixture.unapproved'
check ci/audit_fixtures/DefProof.lean       'FAIL FPLean.AuditFixture.bad .* uses \[sorryAx\]'
check ci/audit_fixtures/UnpinnedDef.lean    'FAIL FPLean.AuditFixture.Weak .*not in ci/statements.sha256'
exit $rc
