module

public import NavierStokes.Energy.MixedSkew
public import NavierStokes.Energy.MixedStage
public import NavierStokes.Energy.GalerkinWeak

/-!
# The unforced finite-stage system with a free normal velocity

The mass correction in the Galerkin construction leaves the Dirichlet
form in the equation. The skew convection has zero energy production.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} [NeZero d] (D : Domain d) (Γ : Set (Point d)) {a b : ℝ}

omit [NeZero d] in
theorem mixed_inner_zero (x : D.NormalGraph Γ) : ⟪x, (0 : D.NormalGraph Γ)⟫ = 0 := by
  rw [D.normalGraph_inner]
  change ⟪D.normalEmbed Γ x, (0 : D.Velocity)⟫ + ⟪x.val.val.snd, (0 : D.Derivs (Point d))⟫ = 0
  rw [inner_zero_right, inner_zero_right, add_zero]

def mixedPlan (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (n : ℕ) (y : D.Velocity) :
    WeakStage (V := D.NormalGraph Γ) (W := D.mixedTrial Γ n) (D.mixedLift Γ n)
      (fun v w => ⟪v.val.val.snd, w.val.val.snd⟫) (fun u v w => D.mixedSkew Γ hd u v w)
      (fun _ _ => 0) a b 1 (D.mixedDatum Γ n y) :=
  (D.mixedSpectral Γ).weakStage (D.mixedInclusion Γ) (fun v w => ⟪v.val.val.snd, w.val.val.snd⟫)
    (D.normalGraph_inner Γ)
    (@Energy.skewDrift (D.NormalGraph Γ) _ (D.normalGraphInnerProduct Γ) _ (D.mixedSkew Γ hd))
    (fun u v w => D.mixedSkew Γ hd u v w)
    (@Energy.skewDrift_test (D.NormalGraph Γ) _ (D.normalGraphInnerProduct Γ) _ (D.mixedSkew Γ hd))
    (fun u => D.mixedSkew_diag Γ hd u u)
    (fun _ => 0) (fun _ _ => 0) (fun _ => D.mixed_inner_zero Γ)
    hab MemLp.zero' 1 n y

structure SolvesMixed (hd : d = 2 ∨ d = 3) (a b : ℝ)
    (y : D.Velocity) (n : ℕ) (u : ℝ → D.mixedTrial Γ n) : Prop where
  initial : u a = D.mixedDatum Γ n y
  ac : AbsolutelyContinuousOnInterval u a b
  diff : ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (deriv u t) t
  deriv_L2 : MemLp (deriv u) 2 (volume.restrict (Icc a b))
  test : ∀ᵐ t, t ∈ Icc a b → ∀ z : D.mixedTrial Γ n,
    HasDerivAt (fun s => ⟪z, u s⟫)
      (-1 * ⟪(D.mixedLift Γ n z).val.val.snd, (D.mixedLift Γ n (u t)).val.val.snd⟫ -
        D.mixedSkew Γ hd (D.mixedLift Γ n (u t)) (D.mixedLift Γ n (u t)) (D.mixedLift Γ n z)) t

theorem solveMixed (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (n : ℕ) (y : D.Velocity) :
    ∃ u, D.SolvesMixed Γ hd a b y n u := by
  let r := D.mixedPlan Γ hd hab n y
  obtain ⟨u, hu, _⟩ := r.solve
  refine ⟨u, hu.initial, hu.ac, ?_, r.deriv u hu, ?_⟩
  · filter_upwards [hu.deriv] with t ht hm
    exact (ht (Icc_subset_uIcc hm)).differentiableAt.hasDerivAt
  · filter_upwards [r.test u hu] with t ht hm z
    simpa only [add_zero] using ht hm z

theorem mixed_approximation (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (y : D.Velocity) :
    ∃ w : ∀ n, ℝ → D.mixedTrial Γ n, ∀ n, D.SolvesMixed Γ hd a b y n (w n) :=
  Classical.axiomOfChoice (fun n => D.solveMixed Γ hd hab n y)

end NavierStokes.Domain
