module

public import NavierStokes.Pressure.LiftSkew
public import NavierStokes.Pressure.LiftWeak
import Mathlib.Tactic.Ring

/-!
# Momentum with unrestricted trace

The pressure reconstruction uses solenoidality in the open domain. The
solution field need not have vanishing normal component on the wall.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped Distributions ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ}

theorem full_gradient_ibp (w : D.gradientGraph (Point d)) (φ : D.Test a b) (t : ℝ) (i j : Fin d) :
    (∫ x, w.val.snd j x i * φ (t,x) ∂D.bulk) =
      -(∫ x, w.val.fst x i * Domain.dx j φ (t,x) ∂D.bulk) := by
  have h := congrArg (fun T : 𝓓'(D.region, Point d) => T (spatialTest φ t))
    ((show D.HasGrad w.val.fst w.val.snd from w.property) j).symm
  dsimp only at h
  rw [Distribution.lineDerivCLM_apply, spatialTest_dx] at h
  change (∫ x, w.val.snd j x i * spatialTest φ t x ∂D.bulk) =
    -(∫ x, w.val.fst x i * spatialTest (Domain.dx j φ) t x ∂D.bulk)
  rw [← testDistribution_coord, ← testDistribution_coord, h]
  rfl

theorem full_lap_integral (w : D.gradientGraph (Point d)) (φ : D.Test a b) (t : ℝ) (i : Fin d) :
    (∫ x, w.val.fst x i * Domain.lap φ (t,x) ∂D.bulk) =
      ∑ j, ∫ x, w.val.fst x i * Domain.dx j (Domain.dx j φ) (t,x) ∂D.bulk := by
  simp only [Domain.lap, sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ =>
    velocity_integrable i (coefficient (Domain.dx j (Domain.dx j φ))) t (w.val.fst)

variable (X : Fin d → D.Test a b) (hx : divTest X = 0)

theorem full_viscosity (w : D.gradientGraph (Point d)) (t : ℝ) :
    ⟪(testPath X hx t).val.snd, w.val.snd⟫ =
      -(∑ i, ∫ x, w.val.fst x i * Domain.lap (X i) (t,x) ∂D.bulk) := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp_rw [testPath_grad, testVelocity_inner, full_gradient_ibp, full_lap_integral,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem full_convection (hd : d = 2 ∨ d = 3) (w : D.gradientGraph (Point d))
    (hw : D.DivFree w.val.fst) (t : ℝ) :
    D.mixedTrilinear (D.fourEmbed (Point d) hd w) w.val.snd (D.VEmbedFour hd (testPath X hx t)) =
      -(∑ i, ∑ j, convPair i j (coefficient (Domain.dx j (X i))) t w.val.fst w.val.fst) := by
  have h := D.mixedTrilinear_skew_full hd hw (Domain.fourEmbed_ae hd w) (testPath X hx t) w
  rw [← neg_eq_iff_eq_neg, ← h, D.mixedTrilinear_apply, Finset.sum_comm (f := fun i j =>
    convPair i j (coefficient (Domain.dx j (X i))) t w.val.fst w.val.fst)]
  apply Finset.sum_congr rfl
  intro j _
  rw [testPath_grad]
  simp only [convPair]
  rw [← integral_finsetSum _ (fun i _ =>
    conv_integrable i j (coefficient (Domain.dx j (X i))) t w.val.fst w.val.fst)]
  apply integral_congr_ae
  filter_upwards [testVelocity_ae (fun i => Domain.dx j (X i)) t, Domain.fourEmbed_ae hd w]
    with x he hw'
  rw [he, hw', PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change w.val.fst x j * (Domain.dx j (X i) (t,x) * w.val.fst x i) =
    w.val.fst x i * w.val.fst x j * Domain.dx j (X i) (t,x)
  ring

variable {u : D.Path} {hd : d = 2 ∨ d = 3} {q : ℝ → D.gradientGraph (Point d)}

theorem full_action (hd : d = 2 ∨ d = 3) (t : ℝ) (w : D.gradientGraph (Point d))
    (hw : D.DivFree w.val.fst) (he : w.val.fst = u t) :
    action u 0 X t =
      -⟪D.VEmbed (deriv (testPath X hx) t), w.val.fst⟫ + fullRate hd w (testPath X hx t) := by
  rw [fullRate, testPath_time_pair X hx w.val.fst t, full_viscosity X hx w t,
    full_convection X hx hd w hw t]
  simp only [action, tested_slice _ _ continuous_zero, he, coefficient_apply, Pi.zero_apply,
    PiLp.zero_apply, zero_mul, integral_zero, sub_zero, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

theorem FullWeak.momentum (h : FullWeak hd q a b) (hu : MemLp u 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, (q t).val.fst = u t)
    (hs : ∀ᵐ t ∂timeMeasure a b, D.DivFree (q t).val.fst) :
    ∃ p : D.Pressure a b, Domain.Momentum u 0 p := by
  apply (evolution_iff hu continuous_zero).mpr
  intro X hx
  rw [← action_integral]
  obtain ⟨hc, ht⟩ := testPath_support X hx
  refine (integral_congr_ae ?_).trans (h _ (testPath_smooth X hx) hc ht)
  filter_upwards [he, hs] with t he' hs'
  exact full_action X hx hd t (q t) hs' he'

end
end NavierStokes.Pressure
