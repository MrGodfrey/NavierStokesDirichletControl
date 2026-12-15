module

public import NavierStokes.Layers.OuterCancel
public import NavierStokes.Remainder.HardyGeometry

/-! # Physical outer velocity and the required layer estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}


def FourierSum.run [Fintype J] (a : FourierSum d J) (δ : ℝ) : Flow d :=
  fun t => a.eval t (t/δ^2)

variable {I M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype N]

def outerZ (a : FourierSum d I) (b : FourierSum d J) (b₁ : FourierSum d K)
    (b₂ : FourierSum d M) (δ : ℝ) : Flow d :=
  δ⁻¹ • a.run δ + b.run δ + δ • b₁.run δ + δ^2 • b₂.run δ

def outerY (U : Flow d) (a : FourierSum d I) (b : FourierSum d J) (b₁ : FourierSum d K)
    (b₂ : FourierSum d M) (c : FourierSum d I) (Z : Flow d)
    (c₂ : FourierSum d N) (δ : ℝ) : Flow d :=
  outerZ a b b₁ b₂ δ + U + δ • (c.run δ + Z) + δ^2 • c₂.run δ

/-- Physical layer fields, with a common final quiet interval for all scales. -/
structure LayerResponse (D : Domain d) (ε κ : ℝ) (Y : Family d) where
  L : Family d
  P : ℝ → ℝ → Point d → ℝ
  C : ℝ
  α : ℝ
  nonneg : 0 ≤ C
  positive : 0 < α
  layer : ∀ δ, 0 < δ → δ ≤ 1 → ContDiff ℝ ∞ (L δ).uncurry
  pressure : ∀ δ, 0 < δ → δ ≤ 1 → ContDiff ℝ ∞ (P δ).uncurry
  initial : ∀ δ, 0 < δ → δ ≤ 1 → EqOn (L δ 0) 0 (closure D.carrier)
  final : ∃ s ∈ Ico 0 ε, ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Ioc s ε,
    EqOn (L δ t) 0 (closure D.carrier) ∧ EqOn (P δ t) 0 (closure D.carrier)
  wall : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier,
    Y δ t x + L δ t x = 0
  div : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier,
    Piola.div (L δ t) x = 0
  size : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier,
    δ * (‖L δ t x‖ + D.wallDist x * ‖fderiv ℝ (L δ t) x‖) ≤ C ∧
      D.wallDist x ^ 2 * ‖fderiv ℝ (L δ t) x‖ ≤ 24 * κ + C * δ
  residual : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier,
    ‖D.pointNS (Y δ + L δ) (P δ) t x - D.pointNS (Y δ) 0 t x‖ ≤
      C * envelope D α δ x

end NavierStokes.Layers
