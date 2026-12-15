import Lean
import Lean.Replay

/-!
# Recheck the project's proof terms in a separate kernel environment

Run after building the root module, with
`lake env lean -j1 -DautoImplicit=false --run tools/Replay.lean`.

The ordinary verifier sees the declarations exported by the module system.
Here we read the private module data as well. We start the replay with
only external dependencies loaded. No project declarations are in the
kernel environment at that point. The kernel checks definitions, inductive
types, theorems, and their dependencies in topological order. We also
check that the kernel recovers the same declarations including all proof
bodies. Like Lean.Replay, we omit generated unsafe recursion helpers and
the auxiliary implementation of an inductive-type tag. No primary result
may depend on such a constant (see tools/check-proofs.sh).
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{ module := `NavierStokes }] {}
  let mut dependencies : Array Import := #[]
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in original.header.moduleNames, data in original.header.moduleData do
    if !(`NavierStokes).isPrefixOf mod then
      dependencies := dependencies.push {module := mod}
      continue
    modules := modules + 1
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        -- A new unsafe declaration is a change that needs review.
        let .defnInfo _ := c | throw <| IO.userError s!"unexpected partial declaration {c.name}"
        let .str _ last := c.name | throw <| IO.userError s!"unexpected name {c.name}"
        unless last == "_unsafe_rec" || c.name == `NavierStokes.Iteration.Mode.ctorIdx._impl do
          throw <| IO.userError s!"unexpected implementation {c.name} in {mod}"
        IO.println s!"compiler auxiliary {c.name} in {mod}"
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"project axiom {c.name} in {mod}"
      if project.contains c.name then
        unless project[c.name]? == some c do
          throw <| IO.userError s!"inconsistent duplicates for {c.name} in {mod}"
        continue
      if c.isTheorem then proofs := proofs + 1
      project := project.insert c.name c
  let base ← importModules dependencies {}
  for m in base.header.moduleNames do
    if (`NavierStokes).isPrefixOf m then
      throw <| IO.userError s!"unexpected project module in base environment: {m}"
  for (n, _) in project do
    if (base.find? n).isSome then
      throw <| IO.userError s!"project name already present in base environment: {n}"
  IO.println s!"replaying {project.size} distinct declarations ({proofs} theorem bodies) from {modules} project modules"
  (← IO.getStdout).flush
  let rebuilt ← base.toKernelEnv.replay project
  for (n, c) in project do
    unless rebuilt.find? n == some c do
      throw <| IO.userError s!"replayed declaration mismatch: {n}"
  IO.println s!"matched {project.size} distinct declarations in the new environment"
  for n in [`NavierStokes.boundaryTracking, `NavierStokes.boundaryDensity,
      `NavierStokes.interiorTracking, `NavierStokes.interiorDensity] do
    let some (.thmInfo a) := project[n]? | throw <| IO.userError s!"missing theorem {n}"
    let some (.thmInfo b) := rebuilt.find? n | throw <| IO.userError s!"not replayed: {n}"
    unless a.type == b.type && a.levelParams == b.levelParams && a.value == b.value do
      throw <| IO.userError s!"kernel replay mismatch: {n}"
    IO.println s!"replayed {n}"
