module

public import NavierStokes.Layers.SmallResponse

/-! # Data and pointwise estimates for the complex-amplitude oscillatory layer -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

variable {d : ℕ} [NeZero d] {J : Type}
variable {ι : Type} [Fintype ι]

def complexSum (n : ι → ℕ) (u : ι → ℂ) (A : ι → ℝ → Point d → Point d) (t θ : ℝ) (x : Point d) : Point d :=
  ∑ i, wave (n i) (u i) θ • A i t x

structure ComplexResponse {D : Domain d} (T : D.TubeWidth) (a b : ℝ) (n : ι → ℕ) (u : ι → ℂ)
    (A : ι → ℝ → Point d → Point d) [Fintype J] (c : FourierSum d J)
    (δ C κ : ℝ) where
  L : ℝ → Point d → Point d
  R : ℝ → Point d → Point d
  P : ℝ → Point d → ℝ
  layer : ContDiff ℝ ∞ L.uncurry
  repair : ContDiff ℝ ∞ R.uncurry
  potential : ContDiff ℝ ∞ P.uncurry
  vanishes : ∀ t ∈ Icc a b, (∀ i, A i t = 0) → (∀ j, c.F j t = 0) →
    ∀ x ∈ closure D.carrier, L t x = 0 ∧ R t x = 0
  wall : ∀ t ∈ Icc a b, ∀ x ∈ frontier D.carrier,
    complexSum n u A t (t / δ^2) x + R t x + δ^2 • c.eval t (t / δ^2) x + L t x = 0
  grad : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, gradient (P t) x = R t x
  laplace : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.vectorLaplace (R t) x = 0
  divL : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Domain.Piola.div (L t) x = 0
  divR : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Domain.Piola.div (R t) x = 0
  small : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖R t x‖ + ‖fderiv ℝ (R t) x‖ ≤ C * δ
  leading : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
    ‖R t x - δ • ∑ i, wave (n i) (-(u i) / root (n i)) (t / δ^2) •
      T.repair (D.surfaceDiv (A i t)) x‖ ≤ C * δ^2
  off : ∀ t, ∀ x ∉ T.core, L t x = 0
  normal : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
    |⟪T.inward x,L t x⟫| ≤ δ * (C * envelope D κ δ x)
  size : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
    ‖L t x‖ + (Metric.infDist x (frontier D.carrier) + δ) * ‖fderiv ℝ (L t) x‖ ≤
      C * envelope D κ δ x
  linear : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
    ‖deriv (fun s => L s x) t - D.vectorLaplace (L t) x‖ ≤ C * envelope D κ δ x
  transport : ∀ t ∈ Icc a b, ∀ (M : ℝ), 0 ≤ M →
    ∀ Y : Point d → Point d, ContDiff ℝ ∞ Y →
      (∀ x ∈ closure D.carrier, ‖Y x‖ + ‖fderiv ℝ Y x‖ ≤ M) →
      (∀ x ∈ frontier D.carrier, |⟪D.normal x,Y x⟫| ≤ M * δ) →
      ∀ x ∈ D.carrier, ‖fderiv ℝ (L t) x (Y x + L t x)‖ ≤
        C * (1 + M) * envelope D κ δ x

end NavierStokes.Layers
