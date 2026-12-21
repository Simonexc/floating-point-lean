import AxiomAuditLib
-- PLANT: a clean fixture; the fixture gate must report that it did not fail
namespace FPLean.AuditFixture
theorem clean : 1 = 1 := rfl
end FPLean.AuditFixture
run_cmd FPLeanAudit.run (includeLocal := true) (checkFiles := false) (requiredFile := none)
