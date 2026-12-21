import Lean

/-!
# Axiom audit logic (shared by `AxiomAuditBuild` and the failing fixtures in `ci/audit_fixtures/`)

`FPLeanAudit.run` checks, in the current environment:

1. **Every declaration** declared in an `FPLean.*` module (and, with `includeLocal`, every
   declaration of the module being elaborated) depends only on `[propext, Classical.choice,
   Quot.sound]` plus the names in `ci/approved_axioms.txt`: theorems, and also `def`s, `opaque`s,
   instances, inductives and every auxiliary constant (a proof packaged as a `def` is caught too).
   There is **no name-based exclusion**: private names, auxiliary `proof_N`/`match_N`/equation
   lemmas and other internal names are checked like any other.
2. **No `axiom` declaration** lives in an `FPLean.*` module (or the local module), unless approved.
3. With `requiredFile`: every name listed there exists and is a theorem (so the headline results
   cannot silently disappear from the audited set), and its type, printed with `pp.all`, is written
   to `typesOut`, one `name<TAB>type` line each; `ci/check_required_types.sh` compares their sha256
   with `ci/required_types.sha256` (so a headline theorem cannot be replaced by a weaker one of the
   same name).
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

def run (includeLocal : Bool) (checkFiles : Bool) (requiredFile : Option System.FilePath)
    (typesOut : Option System.FilePath := none) (statementsFile : Option System.FilePath := none) :
    CommandElabM Unit := do
  let env ← getEnv
  let allowed := baseAllowed ++ (← readNames "ci/approved_axioms.txt")
  let inScope (name : Name) : Option Name :=
    match env.getModuleIdxFor? name with
    | some modIdx =>
      let modName := env.header.moduleNames[modIdx.toNat]!
      if (`FPLean).isPrefixOf modName then some modName else none
    | none => if includeLocal then some env.mainModule else none
  let mut thms : Nat := 0
  let mut others : Nat := 0
  let mut bad : Nat := 0
  let mut pinned : Nat := 0
  let consts := env.constants.map₁.toList ++
    (if includeLocal then env.constants.map₂.toList else [])
  for (name, ci) in consts do
    let some modName := inScope name | continue
    if let .axiomInfo _ := ci then
      unless allowed.contains name do
        bad := bad + 1
        logError m!"FAIL unapproved declared axiom {name} in {modName}"
      continue
    let axs ← liftCoreM (collectAxioms name)
    if let .thmInfo _ := ci then thms := thms + 1 else others := others + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      bad := bad + 1
      logError m!"FAIL {name} ({modName}) uses {extra.toList}"
  if let some f := requiredFile then
    unless ← f.pathExists do
      bad := bad + 1; logError m!"FAIL required-theorem list {f} is missing"
    let mut lines : Array String := #[]
    for n in ← readNames f do
      match env.find? n with
      | some (.thmInfo ti) =>
        let ty ← liftTermElabM <| withOptions (fun o => (o.setBool `pp.all true).insert `pp.maxSteps (.ofNat 100000000)) do
          return toString (← Meta.ppExpr ti.type)
        -- a printed type with an elision (`⋯`) would hash only part of the statement
        if ty.contains '⋯' then
          bad := bad + 1; logError m!"FAIL required {n}: its printed type contains an elision (⋯)"
        -- one line: whitespace runs (line breaks and indentation of the printer) become one space
        let ty := String.ofList (ty.toList.map (fun c => if c.isWhitespace then ' ' else c))
        let ty := " ".intercalate ((ty.splitOn " ").filter (· ≠ ""))
        lines := lines.push s!"{n}\t{ty}"
      | some _ => bad := bad + 1; logError m!"FAIL required {n} is not a theorem"
      | none => bad := bad + 1; logError m!"FAIL required theorem {n} is missing"
    -- every FPLean definition a headline type depends on (transitively, through definition bodies,
    -- types, constructors and recursors; not through theorem proofs) must come from a file recorded
    -- in ci/statements.sha256, so that its meaning is pinned
    if let some sf := statementsFile then
      let hashed : List Name := (← IO.FS.lines sf).toList.filterMap fun l =>
        match (l.splitOn "  ") with
        | [_, path] =>
          if path.startsWith "lean/" && path.endsWith ".lean" then
            some ((path.drop 5).dropEnd 5 |>.toString |>.replace "/" "." |>.toName)
          else none
        | _ => none
      let mut seen : NameSet := {}
      let mut todo : Array Name := #[]
      for n in ← readNames f do
        if let some ci := env.find? n then todo := todo ++ ci.type.getUsedConstants
      let mut unpinned : NameSet := {}
      while h : todo.size > 0 do
        let c := todo.back; todo := todo.pop
        if seen.contains c then continue
        seen := seen.insert c
        let some modName := inScope c | continue
        let some ci := env.find? c | continue
        unless hashed.contains modName do
          unless unpinned.contains c do
            unpinned := unpinned.insert c
            bad := bad + 1
            logError m!"FAIL {c} (used by a headline theorem's statement) is defined in {modName}, whose file is not in ci/statements.sha256"
        todo := todo ++ ci.type.getUsedConstants
        match ci with
        | .defnInfo d => todo := todo ++ d.value.getUsedConstants
        | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
        | .inductInfo d => todo := todo ++ d.ctors.toArray
        | .ctorInfo d => todo := todo.push d.induct
        | _ => pure ()
      pinned := seen.size
    if let some out := typesOut then
      if let some d := out.parent then IO.FS.createDirAll d
      IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
  if checkFiles then
    let mods := env.header.moduleNames
    for m in ← leanModules "lean/FPLean" `FPLean do
      unless mods.contains m do
        bad := bad + 1
        logError m!"FAIL module {m} (a file under lean/FPLean) is not imported by the audit"
  logInfo m!"axiom audit: {thms} theorems and {others} other declarations checked, {pinned} constants in the headline statements' closure, {bad} violations"
  if thms == 0 then logError "axiom audit: no theorems found"

end FPLeanAudit
