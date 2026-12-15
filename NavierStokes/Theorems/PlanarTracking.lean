module

public import NavierStokes.Theorems.InteriorEntry
public import NavierStokes.Harmonic.PlanarGap

/-! # Theorem 1.3 in dimension two

The first step reaches the regular part of the reference trajectory
with arbitrarily small error in the form norm. The quantitative strong
estimate on a fixed box then gives exact tracking by iteration. -/

@[expose] public section

open Set

namespace NavierStokes

noncomputable section

theorem Domain.planarAxis (D : Domain 2) (Q : Set (Point 2)) (hQ : D.IsInteriorControl Q) :
    D.InteriorFromV Q (axis 0) :=
  Linear.Smoothing.planar_prepared hQ (fun S _ G s t _ _ _ _ => Harmonic.planar_gap D G S s t)
    (fun _ b _ _ _ hab hbc _ _ hx _ _ _ hw =>
      Domain.scalar_entry (.inl rfl) (by simp [axis]) hQ hab hx
        (hw.values b (left_mem_Icc.mpr hbc.le)))

/-- All control directions and Leray–Hopf reference paths, with any prescribed tracking time. -/
theorem planarTracking (D : Domain 2) (e : Point 2) (he : ‖e‖ = 1)
    (Q : Set (Point 2)) (hQ : D.IsInteriorControl Q)
    (τ T : ℝ) (hτ : 0 < τ) (hT : τ < T)
    (x : D.Velocity) (hx : x ∈ D.H) (v : D.Path) (hv : D.Free v 0 T) :
    ∃ (ζ : SpaceTime 2 → ℝ) (u : D.Path), InteriorControl Q 0 τ ζ ∧
      D.LerayHopf x (scalarForce e ζ) u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t :=
  Targets.tracking_of_axis (.inl rfl) 0 Domain.planarAxis D e he Q hQ τ T hτ hT x hx v hv

end
end NavierStokes
