import Lean
import Lean.Replay

/-!
Run as a standalone tool with lean --run. No project imports occur in the
tool. Reconstruct the built environment over Std by kernel replay of
the safe declaration difference. Include private and generated declarations.
-/
open Lean

/-- Use Lean's recursive replay, followed by checks against the kernel map.
Some nested recursors are absent from the elaborator's async name trie. -/
def batchCheck (batch : Std.HashMap Name ConstantInfo) (env : Environment) :
    IO Environment := do
  let mut remaining : NameSet := {}
  for (n,c) in batch.toList do
    if !c.isUnsafe && !c.isPartial then remaining := remaining.insert n
  let (_,s) ← StateRefT'.run (s := {env, remaining : Environment.Replay.State}) do
    ReaderT.run (r := {newConstants := batch : Environment.Replay.Context}) do
      Environment.Replay.replayConstants remaining
  let kernel := s.env.toKernelEnv
  for n in s.postponedConstructors do
    match kernel.find? n, batch[n]? with
    | some (.ctorInfo a), some (.ctorInfo b) =>
      unless a == b do throw <| IO.userError s!"Different constructor {n}"
    | _,_ => throw <| IO.userError s!"Missing constructor {n}"
  for n in s.postponedRecursors do
    match kernel.find? n, batch[n]? with
    | some (.recInfo a), some (.recInfo b) =>
      unless a == b do throw <| IO.userError s!"Different recursor {n}"
    | _,_ => throw <| IO.userError s!"Missing recursor {n}"
  return s.env

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := if args.isEmpty then ["IK"] else args
  let base ← importModules #[{module := `Std}] {} 0
  let target ← importModules (mods.toArray.map fun s => {module := s.toName}) {} 0
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut proofs := #[]
  let mut asms := #[]
  let mut skipped := #[]
  for (n,c) in target.constants.toList do
    unless base.constants.contains n do
      if let .axiomInfo _ := c then
        asms := asms.push (n,c.isUnsafe,c.isPartial)
      if c.isTheorem then proofs := proofs.push n
      if c.isUnsafe || c.isPartial then skipped := skipped.push n
      extra := extra.insert n c
  IO.println s!"Imports {mods}, {extra.size} declarations beyond Std, {proofs.size} theorem declarations."
  IO.println s!"Axiom entries {asms.size}. Examples: {asms.toList.take 6}"
  IO.println s!"Safe axiom entries: {(asms.filter fun a => !a.2.1).size}"
  IO.println s!"Unsafe/partial declarations excluded by Lean replay: {skipped.size}"
  if skipped.size > 0 then IO.println s!"First entries: {skipped.toList.take 4}"
  unless proofs.contains `IK.Paper.main && proofs.contains `IK.Paper.square && proofs.contains `IK.Paper.quantitative && proofs.contains `IK.Paper.main_both do
    throw <| IO.userError "Missing theorems"
  if asms.any (fun a => !a.2.1) then throw <| IO.userError "Unexpected safe axiom"
  -- The elaborator's per-module private-name trie must not be shared
  -- between modules. Preserve the entire checked kernel environment.
  let mut checked := base
  let mut count := 0
  let roots := mods.map String.toName
  let mut project := 0
  let mut projectProofs : NameSet := {}
  let mut otherModules := #[]
  for mod in target.header.moduleData, name in target.header.moduleNames do
    if (base.getModuleIdx? name).isSome then continue
    if roots.any (fun root => root.isPrefixOf name) then
      project := project+1
      for c in mod.constants do
        if c.isTheorem then projectProofs := projectProofs.insert c.name
    else otherModules := otherModules.push name
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in mod.constants do
      if extra.contains c.name && !checked.constants.contains c.name then
        batch := batch.insert c.name c
    let next ← try batchCheck batch checked catch e => throw <| IO.userError s!"Module {name} failed: {e}"
    checked := Environment.ofKernelEnv next.toKernelEnv
    count := count + 1
  IO.println s!"Modules processed {count}, with {project} under {mods} including the root."
  IO.println s!"Other modules: {otherModules}"
  IO.println s!"Theorems in {mods} modules: {projectProofs.toList.length}"
  IO.println s!"Theorems in IK namespace: {(proofs.filter (fun n => (`IK).isPrefixOf n)).size}"
  IO.println s!"Safe declarations replayed: {extra.size-skipped.size}"
  for (n,c) in extra.toList do
    if !c.isUnsafe && !c.isPartial && !checked.constants.contains n then
      throw <| IO.userError s!"Missed safe declaration {n}"
    if !c.isUnsafe && !c.isPartial then
      let some d := checked.toKernelEnv.find? n | throw <| IO.userError s!"Missing {n}"
      unless c.type == d.type && c.value? (allowOpaque := true) == d.value? (allowOpaque := true) do
        throw <| IO.userError s!"Type or body mismatch: {n}"
  for n in proofs do
    unless checked.constants.contains n do throw <| IO.userError s!"Missing after replay: {n}"
  let (_, report) := ((proofs.forM CollectAxioms.collect).run checked).run {}
  IO.println s!"Axioms reachable after replay: {report.axioms}"
  for ax in report.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected dependency: {ax}"
  IO.println "Kernel replay passed."
  let watch := [`IK.Indexed.run,`IK.Indexed.step,`IK.Indexed.storage,`IK.IndexedZero.step,
    `IK.Resource.Probe, `IK.Resource.Device.Trace, `IK.Resource.OutputsIn,
    `IK.Resource.Stack.Program.simulation, `IK.Arena.Program.fragment_space, `IK.Matrix.binary_time,
    `IK.Emit.printer, `IK.Machine.Midpoint.correct, `IK.Main.quantitative, `IK.Round.Ceiling,
    `IK.Polarity.lyndon, `IK.IPC.compactSigns, `IK.Uniform.pitts]
  for n in [`IK.Paper.quantitative,`IK.Paper.main_both,`IK.Paper.transitive_both,
      `IK.Paper.budgets_both,`IK.Paper.boards_both,`IK.Paper.main,`IK.Paper.transitive,`IK.Paper.budgets,`IK.Paper.square,
      `IK.Main.quantitative,`IK.Exact.family,`IK.Polarity.lyndon,`IK.Established.twenty,`IK.Complexity.ceiling] do
    unless proofs.contains n do throw <| IO.userError s!"Missing audited theorem {n}"
    let (_,deps) := ((CollectAxioms.collect n).run checked).run {}
    if n == `IK.Polarity.lyndon && !deps.visited.contains `IK.IPC.compactSigns then
      throw <| IO.userError "Missing semantic compactness proof"
    if n == `IK.Paper.quantitative then
      if deps.visited.contains `IK.Resource.Probe || deps.visited.contains `IK.Main.quantitative then
        throw <| IO.userError "Unexpected annotation dependency in the indexed bound"
      for need in [`IK.Indexed.run,`IK.Indexed.step,`IK.Indexed.storage,`IK.IndexedZero.step] do
        unless deps.visited.contains need do
          throw <| IO.userError s!"Missing operational dependency {need}"
    IO.println s!"{n} selected dependencies: {watch.filter deps.visited.contains}"

