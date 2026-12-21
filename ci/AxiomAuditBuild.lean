import FPLean
-- Heavy (≈10 GB, ≈5 min): built here, after the rest of FPLean, so it never runs beside other big jobs.
import FPLean.Trusted.Proofs.ISAExtDecode
import AxiomAuditLib

/-!
# Axiom audit (strict allowlist), run at build time

`lake build AxiomAuditBuild` elaborates this file after building all of `FPLean`; it fails on any
violation found by `FPLeanAudit.run` (`ci/AxiomAuditLib.lean`): a declaration (theorem, def,
opaque, instance, auxiliary) in an `FPLean.*` module
(any name, internal or private included) with an axiom outside `[propext, Classical.choice,
Quot.sound]` plus `ci/approved_axioms.txt`; an unapproved `axiom` declaration in `FPLean.*`; a
headline theorem of `ci/audit_required.txt` missing; a file under `lean/FPLean/` not imported.
CI deletes this module's build outputs first so the check always reruns, and separately runs the
fixtures in `ci/audit_fixtures/`, each of which must fail.
-/

def requiredFile : System.FilePath := "ci/audit_required.txt"

def statementsFile : Option System.FilePath := some "ci/statements.sha256"
def typesOut : System.FilePath := ".lake/work/audit/required_types.txt"

run_cmd FPLeanAudit.run (includeLocal := false) (checkFiles := true) (requiredFile := requiredFile) (typesOut := typesOut) (statementsFile := statementsFile)
