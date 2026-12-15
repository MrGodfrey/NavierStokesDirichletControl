module

public import NavierStokes.Layers.FourierPrimitive
public import NavierStokes.Layers.CollarHarmonic

/-! # Data and pointwise estimates for the linear small-amplitude layer -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

structure FourierSum (d : ℕ) (J : Type) where
  F : J → ℝ → Point d → Point d
  g : J → ℝ → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (Function.uncurry (F j))
  trig : ∀ j, Trig (g j)

variable {d : ℕ} {J : Type}

def FourierSum.eval [Fintype J] (c : FourierSum d J) (t θ : ℝ) (x : Point d) : Point d :=
  ∑ j, c.g j θ • c.F j t x

theorem Trig.bounded {f : Osc} (h : Trig f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, ‖f θ‖ ≤ C := by
  induction h with
  | basic n u =>
    refine ⟨‖u‖,norm_nonneg _,fun θ => ?_⟩
    calc
      _ ≤ ‖u * phase n θ‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ := by simp [phase,Complex.norm_exp]
  | add _ _ ih ik =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hd⟩ := ik
    exact ⟨a+b,add_nonneg ha hb,fun θ => (norm_add_le _ _).trans (add_le_add (he θ) (hd θ))⟩

theorem FourierSum.bounded (c : FourierSum d J) (j : J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, ‖c.g j θ‖ + ‖deriv (c.g j) θ‖ ≤ C := by
  obtain ⟨a,ha,he⟩ := (c.trig j).bounded
  obtain ⟨b,hb,hd⟩ := (c.trig j).derivative.bounded
  exact ⟨a+b,add_nonneg ha hb,fun θ => add_le_add (he θ) (hd θ)⟩

variable {ι : Type} [Fintype ι]

def cosineSum (n : ι → ℕ) (A : ι → ℝ → Point d → Point d) (t θ : ℝ) (x : Point d) : Point d :=
  ∑ i, Real.cos (n i * θ) • A i t x

def envelope (D : Domain d) (c δ : ℝ) (x : Point d) : ℝ :=
  Real.exp (-c * Metric.infDist x (frontier D.carrier) / δ)

structure SmallResponse (D : Domain d) (a b : ℝ) (n : ι → ℕ)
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
    cosineSum n A t (t / δ^2) x + R t x + δ^2 • c.eval t (t / δ^2) x + L t x = 0
  grad : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, gradient (P t) x = R t x
  laplace : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.vectorLaplace (R t) x = 0
  divL : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Domain.Piola.div (L t) x = 0
  divR : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Domain.Piola.div (R t) x = 0
  small : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖R t x‖ + ‖fderiv ℝ (R t) x‖ ≤ C * δ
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
