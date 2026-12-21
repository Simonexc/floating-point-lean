import AxiomAuditLib
-- Must FAIL the audit: a public theorem whose name looks auxiliary (`proof_42`) using an
-- unapproved axiom. `Name.isInternalDetail` is true for it, so the old audit skipped it.
namespace FPLean.AuditFixture
theorem proof_42 : 1 = 2 := sorry
end FPLean.AuditFixture
run_cmd FPLeanAudit.run (includeLocal := true) (checkFiles := false) (requiredFile := none)
