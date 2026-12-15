#!/usr/bin/env bash
# Inspect actual proof terms, including private lemmas of imported project modules.
# Requires a successful build of the entry point. Use NS_PROOF_DETAILS=1 for all names.
set -euo pipefail
source tools/source-files.sh
work=$(mktemp -d)
source_file="$work/ProofCheck.lean"
trap 'rm -f "$source_file"; rmdir "$work"' EXIT
{
  echo 'module'
  ns_library_sources | sed -e '/^NavierStokes[.]lean$/d' -e 's|/|.|g' -e 's/\.lean$//' -e 's/^/import all /'
  cat <<'LEAN'
import Lean
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let details := (← IO.getEnv "NS_PROOF_DETAILS") == some "1"
  for root in #[``NavierStokes.boundaryTracking, ``NavierStokes.boundaryDensity,
      ``NavierStokes.interiorTracking, ``NavierStokes.interiorDensity] do
    let mut seen : NameSet := {}
    let mut modules : NameSet := {}
    let mut todo := #[root]
    let mut proofs := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "missing constant {n}"
      let some idx := env.getModuleIdxFor? n | throwError "no project module for {n}"
      let mod := env.header.moduleNames[idx.toNat]!
      if ci.isUnsafe || ci.isPartial then
        throwError "unsafe or partial dependency {n} in {mod}"
      if let .axiomInfo _ := ci then
        throwError "project axiom {n} in {mod}"
      if (`NavierStokes.Examples).isPrefixOf mod then
        throwError "example {n} used as an input to {root}"
      modules := modules.insert mod
      if ci.isTheorem then
        proofs := proofs + 1
        if (ci.value? (allowOpaque := true)).isNone then
          throwError "missing body for {n} in {mod}"
      for d in ci.getUsedConstantsAsSet do
        let some i := env.getModuleIdxFor? d | continue
        if (`NavierStokes).isPrefixOf env.header.moduleNames[i.toNat]! then
          todo := todo.push d
    for other in [``NavierStokes.boundaryTracking, ``NavierStokes.boundaryDensity,
        ``NavierStokes.interiorTracking, ``NavierStokes.interiorDensity] do
      let expected := other == root ||
        (root == ``NavierStokes.boundaryDensity && other == ``NavierStokes.boundaryTracking)
      unless seen.contains other == expected do
        throwError "unexpected relationship between {root} and {other}"
    IO.println s!"verified {root} with {seen.toList.length} project constants, {proofs} theorem bodies and {modules.toList.length} modules"
    for d in seen do
      if details || d == root || (`NavierStokes.Targets).isPrefixOf d ||
          d == `NavierStokes.Domain.layerDrives || d == `NavierStokes.Domain.scalar_entry ||
          d == `NavierStokes.Stress.Osc.horizontal_entry ||
          d == `NavierStokes.Stress.Rotation.vertical_interior then
        IO.println s!"used by {root}  {d}"
LEAN
} > "$source_file"
lake env lean -j1 -DautoImplicit=false "$source_file"
