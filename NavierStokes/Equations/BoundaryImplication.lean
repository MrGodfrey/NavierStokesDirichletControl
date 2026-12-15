module

public import NavierStokes.Control.RampSolution
public import NavierStokes.Equations.Existence
public import NavierStokes.Equations.BoundaryDensity
public import NavierStokes.Equations.Join

/-!
# From normal boundary tracking to prescribed-time terminal density

All trajectory pieces are actual weak solutions with pressure. The local
homogeneous leg is available independently of any controllability result.
The lift construction gives the exact terminal trace in the H¹ case.
-/

@[expose] public section

namespace NavierStokes.Targets

/-- The complete implication Theorem 1.1 → Theorem 1.2. -/
theorem BoundaryTracking.density (track : BoundaryTracking) : BoundaryDensity :=
  boundaryDensity_of_tracking track (fun _ hd D => D.localFreeOnV hd)
    (fun _ _ D Γ _ => D.normalReach_composes Γ)
    (fun _ hd D Γ _ => ⟨D.rampResidual hd,D.rampSolutions hd Γ⟩)

end NavierStokes.Targets
