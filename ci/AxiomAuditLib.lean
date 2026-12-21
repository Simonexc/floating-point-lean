import Lean

/-!
# Axiom audit logic (shared by `AxiomAuditBuild` and the failing fixtures in `ci/audit_fixtures/`)

`FPLeanAudit.run` checks, in the current environment:

1. **Every theorem** declared in an `FPLean.*` module (and, with `includeLocal`, every theorem of the
   module being elaborated) depends only on `[propext, Classical.choice, Quot.sound]` plus the names
   in `ci/approved_axioms.txt`. There is **no name-based exclusion**: private theorems, auxiliary
   `proof_N`/`match_N`/equation lemmas and other internal names are checked like any other.
2. **No `axiom` declaration** lives in an `FPLean.*` module (or the local module), unless approved.
3. With `requiredFile`: every name listed there exists and is a theorem (so the headline results
   cannot silently disappear from the audited set).
4. With `checkFiles`: every `.lean` file under `lean/FPLean/` is a module of the environment, i.e.
   is imported by the audit (so a file cannot escape by not being imported).

Errors are reported with `logError`, so elaboration (and `lake build`) fails.
-/

open Lean Elab Command

namespace FPLeanAudit

def baseAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def readNames (path : System.FilePath) : IO (List Name) := do
  if ← path.pathExists then
    return (← IO.FS.lines path).toList.filterMap fun l =>
      let l := l.trimAscii.toString
      if l.isEmpty || l.startsWith "#" then none else some l.toName
  else return []

/-- Module names of all `.lean` files below `root` (path components joined with `.`). -/
partial def leanModules (root : System.FilePath) (pfx : Name) : IO (List Name) := do
  let mut acc := []
  for e in ← root.readDir do
    if ← e.path.isDir then
      acc := acc ++ (← leanModules e.path (pfx.str e.fileName))
    else if e.fileName.endsWith ".lean" then
      acc := (pfx.str (e.fileName.dropEnd 5).toString) :: acc
  return acc

def run (includeLocal : Bool) (checkFiles : Bool) (requiredFile : Option System.FilePath) :
    CommandElabM Unit := do
  let env ← getEnv
  let allowed := baseAllowed ++ (← readNames "ci/approved_axioms.txt")
  let inScope (name : Name) : Option Name :=
    match env.getModuleIdxFor? name with
    | some modIdx =>
      let modName := env.header.moduleNames[modIdx.toNat]!
      if (`FPLean).isPrefixOf modName then some modName else none
    | none => if includeLocal then some env.mainModule else none
  let mut checked : Nat := 0
  let mut bad : Nat := 0
  let consts := env.constants.map₁.toList ++
    (if includeLocal then env.constants.map₂.toList else [])
  for (name, ci) in consts do
    let some modName := inScope name | continue
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains name do
        bad := bad + 1
        logError m!"FAIL axiom declaration {name} in {modName} is not approved"
    | .thmInfo _ =>
      let axs ← liftCoreM (collectAxioms name)
      checked := checked + 1
      let extra := axs.filter (fun a => !allowed.contains a)
      unless extra.isEmpty do
        bad := bad + 1
        logError m!"FAIL {name} ({modName}) uses {extra.toList}"
    | _ => pure ()
  if let some f := requiredFile then
    unless ← f.pathExists do
      bad := bad + 1; logError m!"FAIL required-theorem list {f} is missing"
    for n in ← readNames f do
      match env.find? n with
      | some (.thmInfo _) => pure ()
      | some _ => bad := bad + 1; logError m!"FAIL required {n} is not a theorem"
      | none => bad := bad + 1; logError m!"FAIL required theorem {n} is missing"
  if checkFiles then
    let mods := env.header.moduleNames
    for m in ← leanModules "lean/FPLean" `FPLean do
      unless mods.contains m do
        bad := bad + 1
        logError m!"FAIL module {m} (a file under lean/FPLean) is not imported by the audit"
  logInfo m!"axiom audit: {checked} theorems checked, {bad} violations"
  if checked == 0 then logError "axiom audit: no theorems found"

end FPLeanAudit
