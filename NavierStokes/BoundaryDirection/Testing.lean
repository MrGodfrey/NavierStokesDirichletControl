module

public import NavierStokes.Linear.SmoothingSpatial

/-! # Antiperiodic linear residuals in the normal boundary problem -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Smoothing Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b p q s t h δ B M σ : ℝ}
  {R : ℝ → ℝ → Point d → Point d} {k : ℕ}


structure LinearOscillation (D : Domain d) (a h σ : ℝ) (k : ℕ) (B : ℝ)
    (R : ℝ → ℝ → Point d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ × Point d => R z.1 z.2.1 z.2.2)
  odd : ∀ t θ, ∀ x ∈ closure D.carrier, R t (θ+π) x = -R t θ x
  off : ∀ t ∉ Icc (a+σ/2) (a+29*h/32), ∀ θ, ∀ x ∈ closure D.carrier, R t θ x = 0
  bound : ∀ t ∈ Icc a (a+h), ∀ θ, ∀ j ≤ k,
    lpNorm (fun x => iteratedDeriv j (fun s => R s θ x) t) 2 D.bulk ≤ B

end NavierStokes.BoundaryDirection
