import AxiomAuditLib
-- Must FAIL the audit: a headline theorem whose statement uses a definition from a file that is not
-- recorded in ci/statements.sha256 (round-3 item B11 / R3-5). Weakening `Weak` to `True` would not
-- change the theorem's printed type, so its definition has to be pinned.
namespace FPLean.AuditFixture
def Weak : Prop := True
theorem headline : Weak := trivial
end FPLean.AuditFixture
def req : Option System.FilePath := some "ci/audit_fixtures/pin_required.txt"
def stmts : Option System.FilePath := some "ci/statements.sha256"
run_cmd FPLeanAudit.run (includeLocal := true) (checkFiles := false) (requiredFile := req) (statementsFile := stmts)
