import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Apply the gap proof to a previous build of the conditional library

This optional comparison uses the earlier build only for testing. It does
not provide any inputs to the combined library. Run from the new package

    lake env lean --run checks/Previous.lean ../laughlin-core
    lake env lean --run checks/Previous.lean ../laughlin-lean

The old project directories are opened read-only. The two builds must use
the same Lean and mathlib versions.
-/

open Lean

private def sameContents (x y : ConstantInfo) : Bool :=
  x.type == y.type && x.levelParams == y.levelParams && x.value? true == y.value? true

/-- Apply the earlier theorem to the proof at the gap argument. Preserve
each earlier binder and leave the rest of the statement untouched. -/
private def provideGap : Expr → Expr → Option (Expr × Expr)
  | .forallE name domain body bi, proof =>
    if domain.isConstOf `Laughlin.Occupied.Source.unperturbed then
      let gap := mkConst `Laughlin.Occupied.Source.verified
      some (body.instantiate1 gap, mkApp proof gap)
    else do
      let term := mkApp (proof.liftLooseBVars 0 1) (.bvar 0)
      let (ty, val) ← provideGap body term
      return (.forallE name domain ty bi, .lam name domain val bi)
  | _, _ => none

/-- Import the new upstream proof together with the earlier downstream
project. Load that project's declarations ahead of the current ones. -/
private def previous (dir : System.FilePath) : IO Environment := do
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  unless ← (lib / "Laughlin.olean").pathExists do
    throw <| IO.userError "The earlier project must be built first."
  let saved ← searchPathRef.get
  try
    searchPathRef.set (lib :: saved)
    importModules #[{module := `OAI.Analysis.LaughlinFock.Main}, {module := `Laughlin}] {}
  finally
    searchPathRef.set saved

/-- Use the precise terms of the gap proof. The kernel rechecks them in the
earlier environment, which contains the original conditional statements. -/
private def joinGap (now old : Environment) : IO Environment := do
  let (_, deps) := ((CollectAxioms.collect `Laughlin.Occupied.Source.verified).run now).run {}
  let mut batch : Std.HashMap Name ConstantInfo := {}
  for n in deps.visited do
    let some ci := now.toKernelEnv.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if let some x := old.toKernelEnv.find? n then
      unless sameContents x ci do throw <| IO.userError s!"Changed dependency of the gap proof: {n}"
    else
      if ci.isUnsafe || ci.isPartial || ci matches .axiomInfo _ then
        throw <| IO.userError s!"Invalid declaration {n}"
      batch := batch.insert n ci
  unless batch.contains `Laughlin.Occupied.Source.verified do
    throw <| IO.userError "The earlier build already includes the gap theorem."
  let joined ← old.replay batch
  IO.println s!"Replayed {batch.size} missing declarations of the gap proof against the earlier build."
  return joined

private def check (now : Environment) (dir : System.FilePath) : IO Unit := do
  let old ← previous dir
  let modules := old.header.moduleNames.filter ((`Laughlin).isPrefixOf ·)
  if modules.contains `Laughlin.LinkGap then throw <| IO.userError "Expected the previous library."
  IO.println s!"Imported {modules.size} modules of the previous Laughlin library."
  let joined ← joinGap now old
  let mut total := 0
  let mut stats := 0
  let mut matched := 0
  let mut mentioned : NameSet := {}
  let mut names : NameSet := {}
  for (m, data) in old.header.moduleNames.zip old.header.moduleData do
    if !(`Laughlin).isPrefixOf m then continue
    for ci in data.constants do
      let .thmInfo th := ci | continue
      if th.name.isInternal || !th.type.getUsedConstants.contains `Laughlin.Occupied.Source.unperturbed then
        continue
      let original := mkConst th.name (th.levelParams.map Level.param)
      let some (ty, val) := provideGap th.type original | throw <| IO.userError s!"No gap argument in {th.name}"
      if ty.getUsedConstants.contains `Laughlin.Occupied.Source.unperturbed then
        throw <| IO.userError s!"Residual gap argument in {th.name}."
      let decl := Declaration.thmDecl {
        name := `PreviousChecked ++ th.name
        levelParams := th.levelParams
        type := ty
        value := val }
      match joined.addDeclCore 0 decl (cancelTk? := none) with
      | .error e => throw <| IO.userError s!"Rejected {th.name}: {← (e.toMessageData {}).toString}"
      | .ok _ => total := total + 1
      if (`Laughlin.Statistics).isPrefixOf th.name then stats := stats + 1
      if let some curr := now.toKernelEnv.find? th.name then
        unless curr.type == ty && curr.levelParams == th.levelParams do
          throw <| IO.userError s!"Different statement for {th.name}"
        names := names.insert th.name
        mentioned := mentioned ++ ty.getUsedConstantsAsSet
        matched := matched + 1
  for n in [`Laughlin.Statistics.recorded, `Laughlin.Statistics.recorded_limit] do
    unless names.contains n do throw <| IO.userError s!"Missing comparison for {n}"
  IO.println s!"Lean accepted the gap proof in all {total} non-internal theorems with a direct gap argument, including {stats} in Statistics."
  IO.println s!"All {matched} statements shared with the new library match after supplying the proved gap."
  let (_, used) := ((mentioned.toList.forM CollectAxioms.collect).run now).run {}
  let mut alternate := 0
  for n in used.visited do
    let some a := now.toKernelEnv.find? n | throw <| IO.userError s!"Missing dependency {n}"
    let some b := old.toKernelEnv.find? n | throw <| IO.userError s!"New dependency {n}"
    if sameContents a b then continue
    -- Proof terms may change while the proposition stays the same. For
    -- each such pair, ask the kernel to check both proofs in the opposite build.
    let (.thmInfo x, .thmInfo y) := (a, b) | throw <| IO.userError s!"Changed definition {n}"
    unless x.type == y.type && x.levelParams == y.levelParams do
      throw <| IO.userError s!"Changed theorem type {n}"
    for (env, th) in [(now, y), (old, x)] do
      let decl := Declaration.thmDecl {
        name := `OtherProof ++ th.name
        levelParams := th.levelParams
        type := th.type
        value := th.value }
      if let .error e := env.addDeclCore 0 decl (cancelTk? := none) then
        throw <| IO.userError s!"Rejected alternative proof of {n}: {← (e.toMessageData {}).toString}"
    IO.println s!"Cross-checked two proofs of {n}."
    alternate := alternate + 1
  IO.println s!"Matched all {used.visited.size} transitive statement dependencies. Only {alternate} theorem proof terms differed."

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "Give the directory of one earlier conditional build."
  initSearchPath (← findSysroot)
  let now ← importModules #[{module := `Laughlin}] {}
  check now dir
