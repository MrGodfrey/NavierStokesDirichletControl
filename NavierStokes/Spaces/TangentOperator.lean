module

public import NavierStokes.Spaces.SmoothGradient

/-!
# Scalar lifting interface for prescribing a tangential trace
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain

variable {d : ℕ}

/-- The smooth lifting of a scalar normal derivative, with one derivative gained
in the bulk. No regularity of the input outside the smooth subspace is used. -/
structure TangentOperator (D : Domain d) where
  T : (Point d → ℝ) →ₗ[ℝ] (Point d → ℝ)
  smooth : ∀ {f}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f)
  compact : ∀ f, HasCompactSupport (T f)
  zero : ∀ f, ∀ x ∈ frontier D.carrier, T f x = 0
  deriv : ∀ {f}, ContDiff ℝ ∞ f → ∀ x ∈ frontier D.carrier, ∀ v,
    fderiv ℝ (T f) x v = ⟪D.normal x,v⟫ * f x
  bound : ∃ C : ℝ, ∀ (i : Fin d) {f} {z z' : D.Jet ℝ},
    D.Represents z f → D.Represents z' (fun x => fderiv ℝ (T f) x (axis i)) →
      ‖z'‖ ≤ C * ‖z‖

end NavierStokes.Domain
