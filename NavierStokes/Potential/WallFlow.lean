module

public import NavierStokes.Spaces.HighClosure

/-! # Interface for globally defined flows tangent to the wall -/

@[expose] public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- A smooth field tangent to the closed fluid domain. -/
structure IsWallField (U : ℝ → Point d → Point d) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier)
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,U t x⟫ = 0

/-- Forward and backward trajectories with continuous dependence on initial data. -/
structure IsWallFlow (U : ℝ → Point d → Point d) (a : ℝ) (X : ℝ → Point d → Point d) : Prop where
  continuous : ∀ t, ContinuousOn (X t) (closure D.carrier)
  initial : ∀ x ∈ closure D.carrier, X a x = x
  stays : ∀ x ∈ closure D.carrier, ∀ t, X t x ∈ closure D.carrier
  deriv : ∀ x ∈ closure D.carrier, ∀ t, HasDerivAt (fun s => X s x) (U t (X t x)) t

/-- Global existence and interval uniqueness for the class of wall fields. -/
structure WallEvolution : Prop where
  exists_flow : ∀ {U : ℝ → Point d → Point d}, D.IsWallField U → ∀ a : ℝ,
    ∃ X : ℝ → Point d → Point d, D.IsWallFlow U a X
  unique : ∀ {U : ℝ → Point d → Point d}, D.IsWallField U →
    ∀ {a b : ℝ} {γ δ : ℝ → Point d},
    (∀ t ∈ Icc a b, γ t ∈ closure D.carrier) →
    (∀ t ∈ Icc a b, δ t ∈ closure D.carrier) →
    (∀ t ∈ Icc a b, HasDerivAt γ (U t (γ t)) t) →
    (∀ t ∈ Icc a b, HasDerivAt δ (U t (δ t)) t) →
    γ a = δ a → EqOn γ δ (Icc a b)

end NavierStokes.Domain
