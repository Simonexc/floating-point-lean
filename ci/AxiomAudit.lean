import Lean

/-!
# Axiom audit (strict allowlist)

Imports the `FPLean` library and checks every non-internal theorem declared in an `FPLean.*` module.
Its axiom closure must be a subset of `[propext, Classical.choice, Quot.sound]` plus the names listed in
`ci/approved_axioms.txt` (each of which needs a TRUSTED.md entry). This is an allowlist, so `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler` and generated `*._native.*` axioms (native_decide, bv_decide)
all fail it. Exit code 1 on any violation.
-/

open Lean

def baseAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def readApproved (path : System.FilePath) : IO (List Name) := do
  if !(← path.pathExists) then return []
  let lines ← IO.FS.lines path
  return lines.toList.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none else some l.toName

def main (_args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `FPLean }] {} (trustLevel := 0)
  let allowed := baseAllowed ++ (← readApproved "ci/approved_axioms.txt")
  let mut checked := 0
  let mut bad := 0
  for (name, ci) in env.constants.map₁.toList do
    let some modIdx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    unless (`FPLean).isPrefixOf modName do continue
    unless ci matches .thmInfo _ do continue
    if name.isInternalDetail then continue
    let ctx : Core.Context := { fileName := "<axiom-audit>", fileMap := default }
    let (axs, _) ← (collectAxioms name : CoreM (Array Name)).toIO ctx { env }
    checked := checked + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      bad := bad + 1
      IO.eprintln s!"FAIL {name} ({modName}) uses {extra.toList}"
  IO.println s!"axiom audit: {checked} theorems checked, {bad} violations"
  return if bad == 0 && checked > 0 then 0 else 1
