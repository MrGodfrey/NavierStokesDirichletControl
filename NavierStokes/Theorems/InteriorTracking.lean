module

public import NavierStokes.Harmonic.SpatialGap
public import NavierStokes.Three.Tracking

/-! # Theorem 1.3 — exact tracking by a scalar interior control

The prescribed velocity is an arbitrary free Leray–Hopf trajectory.
The compactly supported control acts in the prescribed unit direction.
Equality holds at every time from the specified tracking time onward. -/

@[expose] public section

namespace NavierStokes

/-- Theorem 1.3, in both dimensions and for every nonempty interior control region. -/
theorem interiorTracking : Targets.InteriorTracking :=
  Three.tracking Harmonic.spatial_gap

end NavierStokes
