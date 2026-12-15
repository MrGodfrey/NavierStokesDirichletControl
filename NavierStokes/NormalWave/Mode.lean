module

public import NavierStokes.NormalWave.Components

/-!
# Quantitative normal plane-wave data

The two scalar amplitudes are inward normal velocities. Their mean
tangential interaction uses a fixed oriented direction.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open MeasureTheory

def tangential (D : Domain d) (p F : SpaceTime d → ℝ) (t : ℝ) (x : Point d) :=
  gradient (sectionAt p t) x + F (t,x) • D.normal x

structure Mode (D : Domain d) (e : Point d) (a : SpaceTime d → ℝ) (k : ℕ)
    (L : Set (SpaceTime d)) (R C : ℝ) where
  F : SpaceTime d → ℝ
  G : SpaceTime d → ℝ
  p : SpaceTime d → ℝ
  q : SpaceTime d → ℝ
  E : SpaceTime d → Point d
  smoothF : ContDiff ℝ ∞ F
  smoothG : ContDiff ℝ ∞ G
  smoothP : ContDiff ℝ ∞ p
  smoothQ : ContDiff ℝ ∞ q
  smoothE : ContDiff ℝ ∞ E
  supportF : tsupport F ⊆ L
  supportG : tsupport G ⊆ L
  boundF : Bounded k F R
  boundG : Bounded k G R
  boundP : OnClosure D k p R
  boundQ : OnClosure D k q R
  boundE : OnClosure D k E C
  fluxF : ∀ t, (∫ x, F (t,x) ∂D.surface) = 0
  fluxG : ∀ t, (∫ x, G (t,x) ∂D.surface) = 0
  harmonicP : ∀ t x, x ∈ D.carrier → scalarLap (sectionAt p t) x = 0
  harmonicQ : ∀ t x, x ∈ D.carrier → scalarLap (sectionAt q t) x = 0
  normalF : ∀ t x, x ∈ frontier D.carrier →
    ⟪-D.normal x,gradient (sectionAt p t) x⟫ = F (t,x)
  normalG : ∀ t x, x ∈ frontier D.carrier →
    ⟪-D.normal x,gradient (sectionAt q t) x⟫ = G (t,x)
  zeroF : ∀ t, (∀ y, a (t,y) = 0) → ∀ x, F (t,x) = 0
  zeroG : ∀ t, (∀ y, a (t,y) = 0) → ∀ x, G (t,x) = 0
  zeroP : ∀ t, (∀ y, a (t,y) = 0) → ∀ x ∈ closure D.carrier, p (t,x) = 0
  zeroQ : ∀ t, (∀ y, a (t,y) = 0) → ∀ x ∈ closure D.carrier, q (t,x) = 0
  zeroE : ∀ t, (∀ y, a (t,y) = 0) → ∀ x ∈ closure D.carrier, E (t,x) = 0
  interaction : ∀ t x, x ∈ frontier D.carrier →
    (F (t,x) - G (t,x)) • tangential D p F t x + (F (t,x) + G (t,x)) • tangential D q G t x =
      (-(a (t,x))^2) • direction D e x + E (t,x)

end NavierStokes.NormalWave
