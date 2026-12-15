module

public import NavierStokes.Energy.MixedDynamics
public import NavierStokes.Energy.GalerkinBalance

/-!
# The finite-stage energy equality for the mixed boundary condition
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} [NeZero d] (D : Domain d) (Γ : Set (Point d)) {a b : ℝ}
    {hd : d = 2 ∨ d = 3} {n : ℕ} {y : D.Velocity} {u : ℝ → D.mixedTrial Γ n}

private theorem mixed_test_energy {W G : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {v : ℝ → W} {t : ℝ} {v' : W}
    (K : W → G) (B : W → ℝ) (hB : B (v t) = 0)
    (hder : HasDerivAt v v' t)
    (htest : ∀ z : W, HasDerivAt (fun s => ⟪z, v s⟫)
      (-1 * ⟪K z, K (v t)⟫ - B z) t) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * (0 - 1 * ‖K (v t)‖ ^ 2)) t := by
  have hz := (hasDerivAt_const t (v t)).inner ℝ hder
  rw [inner_zero_left, add_zero] at hz
  have he := hz.unique (htest (v t))
  rw [hB, sub_zero, real_inner_self_eq_norm_sq] at he
  have hu := hder.norm_sq
  rw [he, neg_mul, ← zero_sub] at hu
  exact hu

theorem mixed_energy_ae (h : D.SolvesMixed Γ hd a b y n u) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt (fun s => ‖u s‖ ^ 2)
      (2 * (0 - 1 * ‖(D.mixedLift Γ n (u t)).val.val.snd‖ ^ 2)) t := by
  filter_upwards [h.diff, h.test] with t hder htest ht
  exact mixed_test_energy (W := D.mixedTrial Γ n) (G := D.Derivs (Point d))
    (fun z => (D.mixedLift Γ n z).val.val.snd)
    (fun z => D.mixedSkew Γ hd (D.mixedLift Γ n (u t)) (D.mixedLift Γ n (u t)) (D.mixedLift Γ n z))
    (D.mixedSkew_diag Γ hd _ _) (hder ht) (htest ht)

theorem mixed_continuous (h : D.SolvesMixed Γ hd a b y n u) :
    ContinuousOn u (Icc a b) :=
  h.ac.continuousOn.mono Icc_subset_uIcc

theorem mixed_lift_continuous (h : D.SolvesMixed Γ hd a b y n u) :
    ContinuousOn (fun t => D.mixedLift Γ n (u t)) (Icc a b) :=
  (D.mixedLift Γ n).continuous.comp_continuousOn (D.mixed_continuous Γ h)

theorem mixed_gradient_continuous (h : D.SolvesMixed Γ hd a b y n u) :
    ContinuousOn (fun t => ‖(D.mixedLift Γ n (u t)).val.val.snd‖ ^ 2) (Icc a b) :=
  ((D.normalGradient Γ).continuous.comp_continuousOn (D.mixed_lift_continuous Γ h)).norm.pow 2

theorem mixed_balance (h : D.SolvesMixed Γ hd a b y n u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    ‖u t‖ ^ 2 + 2 * (∫ r in Ioc s t, ‖(D.mixedLift Γ n (u r)).val.val.snd‖ ^ 2) =
      ‖u s‖ ^ 2 := by
  have hb := (integrated_balance (ν := 1) (work := fun _ => 0) h.ac
    (D.mixed_gradient_continuous Γ h) (D.mixed_energy_ae Γ h) hs
    (show t ∈ Icc a b from ⟨hs.1.trans ht.1, ht.2⟩)).2
  simpa only [mul_one, integral_zero, mul_zero, add_zero,
    intervalIntegral.integral_of_le ht.1] using hb

end NavierStokes.Domain
