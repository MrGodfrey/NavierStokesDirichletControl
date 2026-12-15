module

public import NavierStokes.Theorems.BoundaryTracking
public import NavierStokes.Equations.BoundaryImplication

/-! # Theorem 1.2 — normal boundary density at every prescribed time

The implication uses a terminal ramp with the prescribed normal trace.
Its error has zero Dirichlet trace and is small in H¹. -/

@[expose] public section

namespace NavierStokes

/-- Theorem 1.2, including strong terminal continuity and the exact trace. -/
theorem boundaryDensity : Targets.BoundaryDensity :=
  Targets.BoundaryTracking.density boundaryTracking

end NavierStokes
