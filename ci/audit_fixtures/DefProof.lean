import AxiomAuditLib
-- Must FAIL the audit: an unauthorised proof packaged as a `def`, not a theorem (round-2 S7).
-- (The source lint also rejects `sorryAx`; this file is outside lean/ so only the audit sees it.)
namespace FPLean.AuditFixture
def bad : False := sorryAx False false
theorem unrelated : 1 = 1 := rfl
end FPLean.AuditFixture
run_cmd FPLeanAudit.run (includeLocal := true) (checkFiles := false) (requiredFile := none)
