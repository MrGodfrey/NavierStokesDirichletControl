module

public import NavierStokes.Layers.InnerConstruction
public import NavierStokes.Remainder.ShortDrive
public import NavierStokes.Stress.RotationReach

/-! # Instantiating arbitrarily short drives for both dimensions -/

@[expose] public section
noncomputable section

namespace NavierStokes.Domain

theorem layerDrives {d : ℕ} [NeZero d] (D : Domain d) (hd : d = 2 ∨ d = 3) :
    Stress.Osc.Drives D hd := by
  intro N hn hr ha Q hQ
  exact BuildsLayers.short_drive (buildsLayers D) hn ha hr hQ

end NavierStokes.Domain
