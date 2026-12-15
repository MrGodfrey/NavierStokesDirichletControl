module

public import NavierStokes.Energy.GalerkinFrame
import Mathlib.Tactic.Ring

/-!
# Weak form of the finite-dimensional evolution

The coefficient of viscosity is the energy inner product minus the mass
inner product. Explicit function-valued tests avoid any choice of a coordinate
basis once the stage has been constructed.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A solved finite-dimensional system together with its weak equation. -/
structure WeakStage (J : W → V) (G : V → V → ℝ) (T : V → V → V → ℝ) (f : ℝ → V → ℝ)
    (a b ν : ℝ) (x : W) where
  field : ℝ → W → W
  solve : ∃ u, SolvesAE field a b x u ∧ ∀ v, SolvesAE field a b x v → EqOn u v (Icc a b)
  deriv : ∀ u, SolvesAE field a b x u → MemLp (deriv u) 2 (volume.restrict (Icc a b))
  test : ∀ u, SolvesAE field a b x u → ∀ᵐ t, t ∈ Icc a b → ∀ z : W,
    HasDerivAt (fun s => ⟪z, u s⟫)
      (-ν * G (J z) (J (u t)) - T (J (u t)) (J (u t)) (J z) + f t (J z)) t

variable [CompleteSpace V] [CompleteSpace H] {a b : ℝ}

/-- The mass correction exactly cancels the lower-order part of the graph form. -/
noncomputable def Frame.weakStage {j : V → H} (r : Frame j)
    (i : V →L[ℝ] H) (G : V → V → ℝ) (hG : ∀ z w, ⟪z, w⟫ = ⟪i z, i w⟫ + G z w)
    (C : V →L[ℝ] V →L[ℝ] V) (T : V → V → V → ℝ)
    (hC : ∀ u v w, ⟪w, C u v⟫ = -T u v w) (hT : ∀ u, T u u u = 0)
    (g : ℝ → V) (f : ℝ → V → ℝ) (hF : ∀ t x, ⟪x, g t⟫ = f t x)
    (hab : a ≤ b) (hf : MemLp g 2 (volume.restrict (Icc a b))) (ν : ℝ) (n : ℕ) (x : H) :
    WeakStage (r.J n) G T f a b ν (r.data n x) := by
  let P : Dynamics V := ⟨fun _ => 0, fun _ => ν • gram i, fun _ => C⟩
  have h : P.Regular a b := ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩
  have hc : P.Cancel a b := fun _ _ u => (hC u u u).trans (by rw [hT, neg_zero])
  refine ⟨r.field P ν g n, r.solve hab h hc ν hf n x, fun _ hu => r.deriv_L2 hu h hf, ?_⟩
  intro u hu
  filter_upwards [r.test hu] with t ht hm z
  have he := ht hm z
  have htest (v w : V) : ⟪w, P.field t v⟫ - ν * ⟪w, v⟫ =
      -ν * G w v - T v v w := by
    change ⟪w, 0 + ν • gram i v + C v v⟫ - _ = _
    rw [zero_add, inner_add_right, inner_smul_right, gram_inner, hC, hG]
    ring
  rw [htest, hF] at he
  exact he

end NavierStokes.Energy.Galerkin
