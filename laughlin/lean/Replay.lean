import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Replay the proof from an empty kernel environment

After the build, run `lake env lean --run Replay.lean`. The import supplies
the terms to check. Begin the check with no declarations. Include every
logical declaration from both libraries and all their dependencies. Lean's
kernel generates the quotient primitives and the inductive eliminators.
-/

open Lean

private def localModule (n : Name) : Bool :=
  (`OAI).isPrefixOf n || (`Laughlin).isPrefixOf n

/-- Compare types, universe parameters and (including opaque) values. -/
private def sameContents (x y : ConstantInfo) : Bool :=
  x.type == y.type && x.levelParams == y.levelParams && x.value? true == y.value? true

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Laughlin}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut generated := 0
  let mut repeated := 0
  for (modName, data) in full.header.moduleNames.zip full.header.moduleData do
    if localModule modName then
      count := count + 1
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Unexpected project axiom {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          if !ci.name.toString.endsWith "._unsafe_rec" then
            throw <| IO.userError s!"Cannot replay {ci.name}"
          generated := generated + 1
          continue
        if let some old := decls[ci.name]? then
          unless sameContents ci old do
            throw <| IO.userError s!"Inconsistent duplicate {ci.name}"
          repeated := repeated + 1
        decls := decls.insert ci.name ci
  let required := [`OAI.LaughlinFock.thm_fock, `OAI.FockCheck.LaughlinFock.thm_fock,
    `Laughlin.Occupied.Link.hamiltonian_eq, `Laughlin.Occupied.Source.verified,
    `Laughlin.Statistics.recorded, `Laughlin.Statistics.recorded_limit,
    `Laughlin.Statistics.realized_exchange, `Laughlin.Fock.pinned_eq,
    `Laughlin.Fock.records_iff, `Laughlin.Fock.conservation, `Laughlin.Fock.evaluate_eq,
    `Laughlin.Fock.waveRecords_iff, `Laughlin.Fock.estimate, `Laughlin.Fock.exchange,
    `Laughlin.Fock.exchange_limit, `Laughlin.Fock.unit_exchange]
  for n in required do
    unless decls.contains n do throw <| IO.userError s!"Missing theorem {n}"
  IO.println s!"Excluded {generated} compiler-generated ._unsafe_rec helpers."
  IO.println s!"Checked {repeated} duplicate entries for identical contents."
  let (_, deps) := ((decls.keys.forM CollectAxioms.collect).run full).run {}
  let ordinary := [`propext, `Classical.choice, `Quot.sound]
  -- This comparison does not import Init into the verifier's kernel.
  let reference ← importModules #[{module := `Init}] {}
  for n in deps.axioms do
    unless ordinary.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
    let some (.axiomInfo a) := full.toKernelEnv.find? n | throw <| IO.userError s!"Missing {n}"
    let some (.axiomInfo b) := reference.toKernelEnv.find? n | throw <| IO.userError s!"No reference for {n}"
    unless sameContents (.axiomInfo a) (.axiomInfo b) do throw <| IO.userError s!"Altered axiom {n}"
  for n in deps.visited do
    let some ci := full.toKernelEnv.find? n | throw <| IO.userError s!"Unknown dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Nonlogical dependency {n}"
  IO.println s!"The proof depends on {deps.visited.size} distinct declarations including {deps.axioms.toList}."
  -- Generate equality and the four quotient primitives once before processing Init.Prelude.
  let empty ← mkEmptyEnvironment 0
  for (n, _) in empty.constants do throw <| IO.userError s!"Nonempty starting environment at {n}"
  let mut eq : Std.HashMap Name ConstantInfo := {}
  for n in [`Eq, `Eq.refl] do
    let some ci := full.toKernelEnv.find? n | throw <| IO.userError s!"Missing {n}"
    eq := eq.insert n ci
  let some qt := full.toKernelEnv.find? `Quot | throw <| IO.userError "Missing Quot"
  unless qt matches .quotInfo _ do throw <| IO.userError "Expected the quotient primitive"
  let initial ← (← empty.replay eq).replay (({} : Std.HashMap Name ConstantInfo).insert `Quot qt)
  let mut kernel := initial.toKernelEnv
  let mut ex := 0
  for (modName, data) in full.header.moduleNames.zip full.header.moduleData do
    if !localModule modName then
      let mut batch : Std.HashMap Name ConstantInfo := {}
      -- A few external theorems are exported from more than one file.
      -- Use the precise term selected in the final imported environment.
      for n in data.constNames do
        if deps.visited.contains n && (kernel.find? n).isNone then
          let some ci := full.toKernelEnv.find? n | throw <| IO.userError s!"Missing dependency {n}"
          unless !ci.isUnsafe && !ci.isPartial do throw <| IO.userError s!"Invalid dependency {ci.name}"
          if let .axiomInfo _ := ci then
            unless ordinary.contains ci.name do throw <| IO.userError s!"Unexpected axiom {ci.name}"
          batch := batch.insert ci.name ci
      if !batch.isEmpty then
        try
          let next ← (Environment.ofKernelEnv kernel).replay batch
          kernel := next.toKernelEnv
        catch e =>
          throw <| IO.userError s!"In {modName}: {e}"
        ex := ex + 1
        if ex % 500 == 0 then
          IO.println s!"Replayed {ex} dependency modules through {modName}."
          (← IO.getStdout).flush
  IO.println s!"Rechecked dependencies from {ex} external modules starting with an empty kernel environment."
  let mut reused := 0
  for (n, ci) in decls.toArray do
    if let some ext := kernel.find? n then
      unless !localModule n && sameContents ci ext do
        throw <| IO.userError s!"Unexpected redeclaration {n}"
      decls := decls.erase n
      reused := reused + 1
  IO.println s!"Identical project entries verified among the dependencies: {reused}."
  IO.println s!"Rechecking {decls.size} distinct declarations from {count} modules."
  (← IO.getStdout).flush
  -- Copy only the checked kernel environment between batches. Keep
  -- compiler-generated elaborator name indices separate.
  let mut checked := 0
  for (modName, data) in full.header.moduleNames.zip full.header.moduleData do
    if localModule modName then
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if decls.contains ci.name && (kernel.find? ci.name).isNone then
          batch := batch.insert ci.name ci
      try
        let next ← (Environment.ofKernelEnv kernel).replay batch
        kernel := next.toKernelEnv
      catch e =>
        throw <| IO.userError s!"In {modName}: {e}"
      checked := checked + 1
      if checked % 200 == 0 || modName.toString.startsWith "OAI.Analysis.LaughlinFock.Certificate" then
        IO.println s!"Replayed {checked}/{count} through {modName}."
        (← IO.getStdout).flush
  for n in deps.visited do
    let some ci := full.toKernelEnv.find? n | throw <| IO.userError s!"Missing input {n}"
    let some out := kernel.find? n | throw <| IO.userError s!"Missing after replay {n}"
    unless sameContents ci out do throw <| IO.userError s!"Different declaration after replay {n}"
  IO.println s!"Matched the types and values of all {deps.visited.size} declarations with the build."
  let mut finalAxioms : List Name := []
  for (n, ci) in kernel.constants do
    if let .axiomInfo _ := ci then
      unless ordinary.contains n do throw <| IO.userError s!"Unapproved kernel axiom {n}"
      finalAxioms := n :: finalAxioms
  unless finalAxioms.length == 3 && kernel.quotInit do
    throw <| IO.userError "Unexpected kernel foundations"
  IO.println s!"The only axioms in the final kernel environment are {finalAxioms}."
  for n in required do
    let some (.thmInfo _) := kernel.find? n | throw <| IO.userError s!"Expected theorem {n}"
    IO.println s!"Verified {n}"
  IO.println "Kernel replay passed."
