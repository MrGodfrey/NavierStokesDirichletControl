module

-- Theorem 1.1 through Theorem 1.4, in the order of the paper.
public import NavierStokes.Theorems.BoundaryTracking
public import NavierStokes.Theorems.BoundaryDensity
public import NavierStokes.Theorems.InteriorTracking
public import NavierStokes.Theorems.InteriorDensity

-- Consequences and tests on actual data.
public import NavierStokes.Examples.Boundary
public import NavierStokes.Examples.DomainAudit
public import NavierStokes.Examples.FreeReference
public import NavierStokes.Examples.LocalTrace
public import NavierStokes.Examples.Interior
public import NavierStokes.Examples.Patch
public import NavierStokes.Examples.TraceSpace
public import NavierStokes.Examples.Vortex

-- Additional estimates outside the four main import trees.
public import NavierStokes.BoundaryLocal.SmoothLocal
public import NavierStokes.Control.VectorSteering
public import NavierStokes.Energy.BootstrapModified
public import NavierStokes.Energy.IntegratedDissipation
public import NavierStokes.Layers.CollarMixedError
public import NavierStokes.Spaces.WeightedProjection
public import NavierStokes.Stress.PeriodMean
public import NavierStokes.Stress.SmoothScale

/-! Entry point for the four unconditional controllability theorems.

The top-level declarations are `NavierStokes.boundaryTracking`,
`NavierStokes.boundaryDensity`, `NavierStokes.interiorTracking`, and
`NavierStokes.interiorDensity`. Their types are in `Equations.Targets`.
Run `bash tools/check.sh` for the dependency and statement checks. -/
