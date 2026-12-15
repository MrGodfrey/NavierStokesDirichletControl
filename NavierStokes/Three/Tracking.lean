module

public import NavierStokes.Three.Prepared
public import NavierStokes.Theorems.PlanarTracking

/-! Reduction of all directions in both dimensions to the spatial response estimate. -/

@[expose] public section

open Set

namespace NavierStokes.Three

theorem tracking (gap : ∀ (D : Domain 3) Q, D.IsInteriorControl Q → Three.GapLaw D Q) :
    Targets.InteriorTracking :=
  Targets.interiorTracking_of_axes 0 2 Domain.planarAxis
    (fun D _ hQ => three_prepared hQ (gap D))

end NavierStokes.Three
