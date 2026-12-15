module

public import NavierStokes.NormalWave.Envelope
public import NavierStokes.Layers.SmallHarmonic

/-!
# Smooth quantitative Neumann projections

The volume projection subtracts a gradient. A second operator returns a harmonic gradient
with normal trace equal to a surface divergence. All fields vanish off the same time set.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain

structure Projected (D : Domain d) (J : Set ℝ) (k : ℕ) (B : ℝ)
    (F : SpaceTime d → Point d) (q : SpaceTime d → ℝ) where
  p : SpaceTime d → ℝ
  U : SpaceTime d → Point d
  smoothP : ContDiff ℝ ∞ p
  smoothU : ContDiff ℝ ∞ U
  boundP : OnClosure D k p B
  boundU : OnClosure D k U B
  zeroP : ∀ t ∉ J, ∀ x ∈ closure D.carrier, p (t,x) = 0
  zeroU : ∀ t ∉ J, ∀ x ∈ closure D.carrier, U (t,x) = 0
  identity : ∀ t, ∀ x ∈ closure D.carrier, U (t,x) = F (t,x) - gradient (sectionAt p t) x
  div : ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt U t) x = 0
  normal : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,U (t,x)⟫ = q (t,x)

structure SurfaceProjected (D : Domain d) (J : Set ℝ) (k : ℕ) (B : ℝ)
    (q : SpaceTime d → ℝ) where
  p : SpaceTime d → ℝ
  U : SpaceTime d → Point d
  smoothP : ContDiff ℝ ∞ p
  smoothU : ContDiff ℝ ∞ U
  boundP : OnClosure D k p B
  boundU : OnClosure D k U B
  zeroP : ∀ t ∉ J, ∀ x ∈ closure D.carrier, p (t,x) = 0
  zeroU : ∀ t ∉ J, ∀ x ∈ closure D.carrier, U (t,x) = 0
  identity : ∀ t, ∀ x ∈ closure D.carrier, U (t,x) = gradient (sectionAt p t) x
  div : ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt U t) x = 0
  normal : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,U (t,x)⟫ = q (t,x)

end NavierStokes.NormalWave
