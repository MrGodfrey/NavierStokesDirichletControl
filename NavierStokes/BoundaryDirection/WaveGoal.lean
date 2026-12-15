module

public import NavierStokes.BoundaryDirection.Testing
public import NavierStokes.BoundaryDirection.LinearGoal
public import NavierStokes.NormalOuter.Local

/-! # Estimates of the oscillatory increment on a shrinking interval -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave Domain

variable {d : ℕ}

structure WaveStep (D : Domain d) (K : Set (Point d)) (a h σ : ℝ) (k m : ℕ) (B δ : ℝ)
    (U G err : SpaceTime d → Point d) where
  E : SpaceTime d → Point d
  P : SpaceTime d → ℝ
  R₁ : ℝ → ℝ → Point d → Point d
  R₂ : SpaceTime d → Point d
  g : SpaceTime d → ℝ
  smooth : ContDiff ℝ ∞ E
  pressure : ContDiff ℝ ∞ P
  oscillation : LinearOscillation D a h σ k B R₁
  higher : ContDiff ℝ ∞ R₂
  off : Quiet D (Icc (a+σ/2) (a+29*h/32)) E
  off₂ : Quiet D (Icc (a+σ/2) (a+29*h/32)) R₂
  div : ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt E t) x = 0
  speed : ∀ t, ∀ x ∈ D.carrier, ‖E (t,x)‖ ≤ B*(Real.sqrt δ)⁻¹
  space : ∀ t, ∀ x ∈ D.carrier, JetBound 2 (sectionAt E t) x (B*(Real.sqrt δ)⁻¹*δ⁻¹^2)
  time : ∀ t, ∀ x ∈ D.carrier, ‖deriv (fun s => E (s,x)) t‖ ≤ B*(Real.sqrt δ)⁻¹*δ⁻¹^2
  residual : ∀ t ∈ Icc (a+σ/2) (a+29*h/32), ∀ x ∈ D.carrier,
    D.pointNS (sectionAt (U+E)) (sectionAt P) t x - D.pointNS (sectionAt U) 0 t x =
      R₁ t (t/δ^2) x + R₂ (t,x)
  weighted₁ : ∀ t ∈ Icc a (a+h), lpNorm (fun x => D.wallDist x • R₁ t (t/δ^2) x) 2 D.bulk ≤ B*δ
  weighted₂ : ∀ t ∈ Icc a (a+h), lpNorm (fun x => D.wallDist x • R₂ (t,x)) 2 D.bulk ≤ B^2*Real.sqrt δ
  norm₂ : ∀ t ∈ Icc a (a+h), lpNorm (sectionAt R₂ t) 2 D.bulk ≤ B^2*(Real.sqrt δ)⁻¹
  control : InteriorControl K a (a+h) g
  jets : ∀ z, JetBound m g z (B*(Real.sqrt δ)⁻¹*δ⁻¹^(2*m))
  wall : ∀ t, ∀ x ∈ frontier D.carrier, G (t,x) + err (t,x) + E (t,x) = g (t,x) • D.normal x

end NavierStokes.BoundaryDirection
