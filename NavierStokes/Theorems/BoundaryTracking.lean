module

public import NavierStokes.Equations.TrackingEquivalence
public import NavierStokes.BoundaryDirection.NormalEntry
public import NavierStokes.BoundaryDirection.ChoiceGain
public import NavierStokes.BoundaryDirection.WaveStep

/-! # Theorem 1.1 — exact tracking by a scalar normal boundary drive

The patch used in the iteration is chosen inside the requested subpatch.
The reduction to a form state also covers data with nonzero weak normal
trace on the original control region. -/

@[expose] public section

namespace NavierStokes

/-- Theorem 1.1, including the localized smooth control in the homogeneous case. -/
theorem boundaryTracking : Targets.BoundaryTracking := by
  apply Targets.boundaryTracking_iff_prepared.mpr
  intro d hd D Γ _ Γ₀ hΓ₀ hs
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> decide⟩
  classical
  obtain ⟨z,hz⟩ := hΓ₀.1
  obtain ⟨T⟩ := D.tubeWidth_exists
  obtain ⟨P⟩ := BoundaryDirection.patch_exists T hΓ₀ hz
  exact Linear.Boundary.normal_prepared (P := P) P.wave_supply hd hs (P.margin_transfer hd hs)

end NavierStokes
