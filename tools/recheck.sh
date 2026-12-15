#!/usr/bin/env bash
# Optional, local checks of the already built deliverable.
# Run "bash tools/check.sh" first. No proof terms go to a remote service.
set -euo pipefail
export LEAN_NUM_THREADS=1
bin="$(lean --print-prefix)/bin"
lean tools/CheckEnvironment.lean
case "${1:-kernel}" in
  kernel)
    lake env lean -j1 -DautoImplicit=false --run tools/Replay.lean
    ;;
  modules)
    # Separate processes avoid sharing imported environments between modules.
    for name in BoundaryTracking BoundaryDensity InteriorTracking InteriorDensity; do
      lake env "$bin/leanchecker" -v "NavierStokes.Theorems.$name"
    done
    ;;
  external)
    # One export of four declarations and their transitive dependencies.
    # The requested names are also checked in Nanoda's pretty-printer selection.
    lake env "$bin/leanexport" NavierStokes -- \
      NavierStokes.boundaryTracking NavierStokes.boundaryDensity \
      NavierStokes.interiorTracking NavierStokes.interiorDensity |
      "$bin/nanoda_bin" tools/nanoda.json
    ;;
  *)
    echo 'Usage: bash tools/recheck.sh [kernel|modules|external]' >&2
    exit 2
    ;;
esac
