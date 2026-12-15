module

public import NavierStokes.Spaces.Sobolev

/-!
# Scalar weak derivatives of all orders

A list of axes identifies a derivative, with each additional weak
derivative prepended. No boundary condition is imposed.
-/

@[expose] public section

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- A compatible family of all scalar partial derivatives in L². -/
def GradTower (g : List (Fin d) → D.Bulk ℝ) : Prop :=
  ∀ l, D.HasGrad (g l) (WithLp.toLp 2 fun i => g (i :: l))

/-- All orders of distributional derivatives on the fluid domain belong to L². -/
def HasAllGrad (u : D.Bulk ℝ) : Prop :=
  ∃ g : List (Fin d) → D.Bulk ℝ, g [] = u ∧ D.GradTower g

end NavierStokes.Domain
