import FPLean

/-!
# Compared files hold only approved declarations (Checkpoint 1)

`ci/check_approved.sh` compares every `file` of `ci/approved_statements.txt` whole with the
owner-controlled ref `approved/cp2`. A whole-file comparison would silently freeze any declaration that
is *not* approved but sits in a compared file. This check, run at build time in the CI `lean` job
(`lake build ApprovedDeclsCheck`, after deleting its outputs so it always reruns), fails if

1. a compared file defines a declaration that is not listed as `decl` in the manifest, other than a
   compiler-generated auxiliary (internal names, `match_`/`proof_`/`eq_` helpers, recursors,
   `casesOn`/`noConfusion`/`ctorIdx`/`brecOn`/`below`/`injEq`/`sizeOf_spec`, derived-instance internals)
   or a constructor of a listed inductive;
2. a listed `decl` does not exist, or is not defined in a compared file;
3. a compared file is not a module of the environment.

It reads the manifest at HEAD. (The comparator separately makes HEAD's manifest keep every entry of
the ref's copy.)
-/

open Lean Elab Command

namespace FPLeanApprovedCheck

def autoLast : List String :=
  ["rec", "casesOn", "recOn", "noConfusionType", "noConfusion", "ctorIdx", "ctorElimType", "ctorElim",
   "below", "brecOn", "binductionOn", "go", "elim", "inj", "injEq", "sizeOf_spec"]

def strs (n : Name) : List String := n.components.map toString

/-- Compiler-generated auxiliary, covered by its parent. -/
def isAux (env : Environment) (n : Name) : Bool :=
  let cs := strs n
  n.isInternal || n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || isRecCore env n ||
  cs.any (fun c => c.startsWith "_" || c.startsWith "match_" || c.startsWith "proof_" ||
    c.startsWith "eq_" || c == "brecOn" || c == "below") ||
  autoLast.contains (cs.getLastD "") ||
  (cs.length ≥ 2 && (cs[cs.length - 2]!).startsWith "inst")

def moduleOfPath (p : String) : Option Name :=
  if p.startsWith "lean/" && p.endsWith ".lean" then
    some ((p.drop 5).dropRight 5 |>.toString.splitOn "/" |>.foldl (fun acc s => acc.str s) .anonymous)
  else none

def run : CommandElabM Unit := do
  let env ← getEnv
  -- APPROVED_MANIFEST overrides the path, for the negative fixtures of ci/approved_decls_check.sh
  let path := (← IO.getEnv "APPROVED_MANIFEST").getD "ci/approved_statements.txt"
  let lines ← IO.FS.lines path
  let mut files : Array Name := #[]
  let mut decls : NameSet := {}
  for l in lines do
    let ws := (l.splitOn " ").filter (· ≠ "")
    match ws with
    | ["file", p] =>
      match moduleOfPath p with
      | some m => files := files.push m
      | none => logError m!"approved-decls: FAIL bad file path {p}"
    | ["decl", d] => decls := decls.insert d.toName
    | _ => pure ()
  if files.isEmpty then logError "approved-decls: FAIL the manifest lists no files"
  let mods := env.header.moduleNames
  for m in files do
    unless mods.contains m do logError m!"approved-decls: FAIL compared file {m} is not a module"
  let mut bad : Nat := 0
  let mut seen : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless files.contains m do continue
    seen := seen + 1
    if decls.contains n || isAux env n then continue
    if let .ctorInfo c := ci then
      if decls.contains c.induct then continue
    logError m!"approved-decls: FAIL {n} is defined in the compared file {m} but is not an approved declaration (move it to another file, or have it approved)"
    bad := bad + 1
  for d in decls.toList do
    match env.getModuleIdxFor? d with
    | none => logError m!"approved-decls: FAIL listed declaration {d} does not exist"
    | some i =>
      unless files.contains mods[i.toNat]! do
        logError m!"approved-decls: FAIL listed declaration {d} is defined in {mods[i.toNat]!}, not in a compared file"
  if bad == 0 then
    logInfo m!"approved-decls: {files.size} compared files, {seen} constants, every one approved or auxiliary; {decls.toList.length} listed declarations"

end FPLeanApprovedCheck

run_cmd FPLeanApprovedCheck.run
