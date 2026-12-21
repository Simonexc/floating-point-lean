import AxiomAuditLib
-- Must FAIL the audit: a private theorem using an unapproved axiom (sorryAx).
namespace FPLean.AuditFixture
private theorem hidden : 1 = 2 := sorry
end FPLean.AuditFixture
run_cmd FPLeanAudit.run (includeLocal := true) (checkFiles := false) (requiredFile := none)
