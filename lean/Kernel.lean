import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`PalSieve).isPrefixOf n || (`Radical).isPrefixOf n

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  for group in ["Radical", "PalSieve"] do
    let base : System.FilePath := System.FilePath.mk dir / group
    let files ← base.readDir
    for fn in (files.qsort fun a b => a.fileName < b.fileName) do
      unless fn.path.extension == some "olean" do continue
      let mod := (group ++ "." ++ fn.fileName.dropRight 6).toName
      modules := modules.insert mod
      let (data, _) ← readModuleData fn.path
      for dep in data.imports do
        if localModule dep.module then
          required := required.insert dep.module
        else if !libs.any (fun i => i.module == dep.module) then
          libs := libs.push dep
      for c in data.constants do
        match c with
        | .thmInfo _ => proofs := proofs+1
        | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
        | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
        if let some prev := decls[c.name]? then
          let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
          let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
          unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
            throw <| IO.userError s!"inconsistent theorems {c.name}"
          repeats := repeats+1
          continue
        decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  for key in [`PalSieve.theorem_one, `PalSieve.theorem_three, `PalSieve.tail_obstruction,
      `PalSieve.small_range, `PalSieve.tuxanidy_inputs, `RadicalSieve.radical_large_sieve,
      `PalSieve.Conventions.squarefree_list_version, `PalSieve.Conventions.digit_bound,
      `PalSieve.Conventions.tail_counterexample] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} declarations, {proofs} theorem entries, {repeats} exact repeats."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
