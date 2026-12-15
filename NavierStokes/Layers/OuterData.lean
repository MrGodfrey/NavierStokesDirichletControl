module

public import NavierStokes.Layers.SmallBasis
public import NavierStokes.Potential.MotionSlow

/-! # Smooth modal data for the outer expansion -/

@[expose] public section

open Set
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

open Layers

variable {d : ℕ} {J : Type} (D : Domain d)

/-- Harmonic gradients with a compact time support for both field and potential. -/
def OuterHarmonic (ε : ℝ) (F : FourierSum d J) : Prop :=
  ∀ j, tsupport (F.F j) ⊆ Ioo 0 ε ∧
    (∀ t ∈ Icc 0 ε, D.SmoothSolenoidal (F.F j t)) ∧
    ∃ p : ℝ → Point d → ℝ, ContDiff ℝ ∞ (Function.uncurry p) ∧ tsupport p ⊆ Ioo 0 ε ∧
      ∀ t ∈ Icc 0 ε, EqOn (gradient (p t)) (F.F j t) D.carrier

/-- Smooth impermeable solenoidal modes confined to the active interval. -/
def OuterTangent (ε : ℝ) (F : FourierSum d J) : Prop :=
  ∀ j, tsupport (F.F j) ⊆ Ioo 0 ε ∧
    ∀ t ∈ Icc 0 ε, D.SmoothSolenoidal (F.F j t) ∧
      ∀ x ∈ frontier D.carrier, ⟪D.normal x, F.F j t x⟫ = 0

end NavierStokes.Domain
