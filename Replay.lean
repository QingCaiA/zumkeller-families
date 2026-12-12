import Lean.Replay
import Lean.Util.CollectAxioms
import Lean

/-!
This driver reads the libraries as *data*. The fresh environment receives
only external imports. Each replayed declaration is checked for additional
axioms, including declarations not exported in the statement list.
-/
open Lean

private def localModule (m : Name) : Bool :=
  (`ZFamily).isPrefixOf m || (`ZTower).isPrefixOf m

private def readClosure (mods : List Name) :
    IO (Array Import × Std.HashMap Name ConstantInfo × Array (Name × Name)) := do
  let mut deps := #[]
  let mut table := {}
  let mut entries := #[]
  for m in mods do
    if !localModule m then throw <| IO.userError s!"Unexpected module {m}"
    let (obj, _) ← readModuleData (← findOLean m)
    for imp in obj.imports do
      if localModule imp.module then
        if !mods.contains imp.module then throw <| IO.userError s!"Missing {imp.module}"
      else
        deps := deps.push imp
    for c in obj.constants do
      let bad := match c with
        | .axiomInfo _ | .quotInfo _ => true
        | _ => c.isPartial || c.isUnsafe
      if bad || table.contains c.name then throw <| IO.userError s!"Rejected {c.name} in {m}"
      table := table.insert c.name c
      entries := entries.push (m, c.name)
    IO.println s!"Read {obj.constants.size} from {m}"
  return (deps, table, entries)

private def auditOne (env : Environment) (decl : Name) : IO Bool := do
  let some c := env.find? decl | throw <| IO.userError s!"Missing constant {decl}"
  let (_, trace) := ((CollectAxioms.collect decl).run env).run {}
  for a in trace.axioms do
    if a != `Classical.choice && a != `propext && a != `Quot.sound then
      throw <| IO.userError s!"Forbidden dependency {a} in {decl}"
  return c matches .thmInfo _

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  if !names.contains `ZFamily || !names.contains `ZTower.Basic then
    throw <| IO.userError "Expected both libraries"
  let (imports, data, items) ← readClosure names
  let clean ← importModules imports {} 0
  if clean.header.moduleNames.any localModule then throw <| IO.userError "Contaminated imports"
  for (_, n) in items do
    if clean.contains n then throw <| IO.userError s!"Existing declaration {n}"
  IO.println "Starting kernel replay from an environment without either library"
  let env ← Environment.replay data clean
  let mut own := 0
  let mut thms := 0
  let mut totalThms := 0
  for (m, n) in items do
    let isThm ← auditOne env n
    if isThm then totalThms := totalThms + 1
    if (`ZFamily).isPrefixOf m then
      own := own + 1
      if isThm then thms := thms + 1
  IO.println s!"Kernel replay and transitive axiom check passed for {items.size} constants ({totalThms} theorem constants)"
  IO.println s!"Of these ZFamily contributes {own} constants ({thms} theorem constants)"
  IO.println "Allowed dependencies only: propext, Classical.choice, Quot.sound"
