import Lean
import Lean.Replay
open Lean

/- A second pass from a fresh environment containing only the imports of WPP.Base.
   Read the transitive WPP import graph, reject project axioms and replay all safe
   declarations. Imported Mathlib constants are outside this replay. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (base, _) ← readModuleData (← findOLean `WPP.Base)
  let env ← importModules base.imports {} (trustLevel := 0)
  let mut seen : NameSet := {}
  let mut todo := [`WPP]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut nThms := 0
  let mut nModules := 0
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let (info, _) ← readModuleData (← findOLean m)
    nModules := nModules + 1
    for imp in info.imports do
      if (`WPP).isPrefixOf imp.module then
        todo := imp.module :: todo
    for c in info.constants do
      if (c.isUnsafe || c.isPartial) && c.name.toString.endsWith "._unsafe_rec" then
        IO.println s!"Ignoring generated code for evaluation only: {c.name}"
        continue
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"non-total declaration {c.name}"
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"project axiom {c.name}"
      if c.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"placeholder in {c.name}"
      if let .thmInfo _ := c then nThms := nThms + 1
      decls := decls.insert c.name c
  IO.println s!"Loaded {nModules} project modules, {decls.size} constants ({nThms} theorem declarations including generated ones)."
  let checked ← Environment.replay decls env
  for n in [`WPP.Paper.guarantee, `WPP.IntSearch.dispatch, `WPP.Grid.encoded_optimum, `WPP.Paper.model_iff,
            `WPP.approximation, `WPP.Trace.correct, `WPP.trace_exists, `WPP.J.join_property, `WPP.DS.pack_property,
            `WPP.approximation_of_joins, `WPP.lp_attained, `WPP.certified, `WPP.ratio_with_size, `WPP.conditional_approximation, `WPP.integral_flow_decomposition,
            `WPP.recover, `WPP.Run.bound, `WPP.makeRun, `WPP.Example.optimum, `WPP.Parameters.optimal, `WPP.Mixed.transfer] do
    unless (checked.find? n).isSome do throw <| IO.userError s!"missing {n}"
  IO.println "Kernel replay succeeded for all project modules. Inspect the explicit hypotheses in review/MainClaim.lean."
