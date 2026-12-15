#!/usr/bin/env bash
# Run from the repository root. Check the full project module list.
set -euo pipefail
source tools/source-files.sh
if command -v sha256sum >/dev/null; then
  sha256sum -c state/baseline.sha256
else
  shasum -a 256 -c state/baseline.sha256
fi
lean --version
lean tools/CheckEnvironment.lean
lake build NavierStokes
lean -j1 -DautoImplicit=false --run tools/CheckLocks.lean
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean tools/Audit.lean | tee "$log"
# Check both directions, including modules imported only transitively.
diff -u <(ns_library_sources |
    sed -e 's|/|.|g' -e 's/\.lean$//' | LC_ALL=C sort) \
  <(sed -n 's/^checked-module //p' "$log" | LC_ALL=C sort)
lake env lean -j1 -DautoImplicit=false tools/Statements.lean
bash tools/check-proofs.sh
