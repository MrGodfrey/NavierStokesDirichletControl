module

public import NavierStokes.Potential.RungeNeumann
public import NavierStokes.Spaces.HighRunge

/-! # Interior point controllability of the Neumann gradient -/

@[expose] public section

open Set MeasureTheory
open scoped Distributions

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem runge_point (hd : 1 < d) {B : Set (Point d)} (hB : D.IsInteriorControl B)
    {x : Point d} (hx : x ∈ D.carrier) (hxB : x ∉ B) (b : Point d) :
    ∃ φ : 𝓓(D.region, ℝ), tsupport φ ⊆ B ∧ (∫ y, φ y) = 0 ∧
      gradient (D.testPotential φ) x = b :=
  D.runge_point_of_continuous hd hB hx hxB (fun _ hK => D.neumann_point_continuous x hx hK) b

end NavierStokes.Domain
