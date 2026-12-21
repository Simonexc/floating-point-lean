import AxiomAuditLib
-- Must FAIL the audit: an unapproved `axiom` declaration (even if no theorem uses it).
namespace FPLean.AuditFixture
axiom unapproved : False
end FPLean.AuditFixture
run_cmd FPLeanAudit.run (includeLocal := true) (checkFiles := false) (requiredFile := none)
