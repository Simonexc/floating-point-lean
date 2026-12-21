import FPLean
-- Heavy (≈10 GB, ≈5 min): built here, after the rest of FPLean, so it never runs beside other big jobs.
import FPLean.Trusted.Proofs.ISAExtDecode
import Lean

/-!
# Axiom audit (strict allowlist), run at build time

`lake build AxiomAuditBuild` elaborates this file after building all of `FPLean`; it fails if any
non-internal theorem declared in an `FPLean.*` module has an axiom outside
`[propext, Classical.choice, Quot.sound]` plus the names listed in `ci/approved_axioms.txt`
(each of which needs a TRUSTED.md entry). Same check as `ci/AxiomAudit.lean`, but run inside Lake's
build so that module paths of every package (including ProofLib, which spreads `ProofLib.*` over two
packages) resolve. CI deletes this module's build outputs first so the check always reruns.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let base : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let path : System.FilePath := "ci/approved_axioms.txt"
  let approved ← if ← path.pathExists then
      pure <| (← IO.FS.lines path).toList.filterMap fun l =>
        let l := l.trimAscii.toString
        if l.isEmpty || l.startsWith "#" then none else some l.toName
    else pure []
  let allowed := base ++ approved
  let mut checked := 0
  let mut bad := 0
  for (name, ci) in env.constants.map₁.toList do
    let some modIdx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    unless (`FPLean).isPrefixOf modName do continue
    unless ci matches .thmInfo _ do continue
    if name.isInternalDetail then continue
    let axs ← liftCoreM (collectAxioms name)
    checked := checked + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      bad := bad + 1
      logError m!"FAIL {name} ({modName}) uses {extra.toList}"
  logInfo m!"axiom audit: {checked} theorems checked, {bad} violations"
  if checked == 0 then logError "axiom audit: no theorems found"
