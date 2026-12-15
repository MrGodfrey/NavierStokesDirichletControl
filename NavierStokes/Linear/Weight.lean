module

public import NavierStokes.Strong.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential conjugation for a time-dependent first order perturbation

A drift of norm at most M is allowed to act on the full form domain.
Conjugating the solution by the exponential below makes its Volterra
operator 1/2-Lipschitz on continuous form-domain paths.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology NNReal

noncomputable section

namespace NavierStokes.Linear

variable {a b M t s : ℝ}

def weight (a M t : ℝ) := Real.exp (2 * M^2 * (t-a))

theorem weight_pos (a M t : ℝ) : 0 < weight a M t := Real.exp_pos _

theorem weight_ge (M : ℝ) (ht : a ≤ t) : 1 ≤ weight a M t :=
  Real.one_le_exp (by have := sub_nonneg.mpr ht; positivity)

theorem weight_mono (a M : ℝ) (ht : s ≤ t) : weight a M s ≤ weight a M t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht a) (by positivity))

theorem weight_continuous (a M : ℝ) : Continuous (weight a M) := by
  unfold weight
  fun_prop

theorem weight_integral (a M t : ℝ) :
    (∫ r in a..t, (M * weight a M r)^2) = ((weight a M t)^2-1)/4 := by
  have hd (r : ℝ) : HasDerivAt (fun u => weight a M u ^ 2 / 4)
      ((M * weight a M r)^2) r := by
    have h := ((((hasDerivAt_id' r).sub_const a).const_mul (2 * M^2)).exp.pow 2).div_const 4
    convert h using 1
    · rfl
    norm_num [weight]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (show IntervalIntegrable (fun r => (M * weight a M r)^2) volume a t from
      (continuous_const.mul (weight_continuous a M) |>.pow 2).intervalIntegrable a t)
  rw [he,show weight a M a = 1 by simp [weight]]
  ring

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
theorem weighted_estimate {f : ℝ → H} {C : ℝ} {y : V}
    (ht : t ∈ Icc a b) (hC : 0 ≤ C) (hf : MemLp f 2 (timeMeasure a b))
    (hb : ∀ᵐ r ∂timeMeasure a b, ‖f r‖ ≤ M * weight a M r * C)
    (h : ‖y‖^2 ≤ ∫ r in a..t, ‖f r‖^2) :
    ‖(weight a M t)⁻¹ • y‖ ≤ (1/2 : ℝ) * C := by
  have hi := (Stokes.sq_interval hf (ht.1.trans ht.2)).mono_set
    (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hj : IntervalIntegrable (fun r => (M * weight a M r)^2*C^2) volume a t :=
    (((continuous_const.mul (weight_continuous a M)).pow 2).mul continuous_const).intervalIntegrable _ _
  have hle : ∀ᵐ r ∂volume.restrict (Ioc a t), ‖f r‖^2 ≤ (M * weight a M r)^2*C^2 := by
    filter_upwards [ae_mono (Energy.timeMeasure_Ioc_le le_rfl ht.2) hb] with r hr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hle
  have h' := h.trans (intervalIntegral.integral_mono_ae_restrict ht.1 hi hj hle)
  rw [intervalIntegral.integral_mul_const,weight_integral] at h'
  have hp := weight_pos a M t
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [h',sq_nonneg C]

end NavierStokes.Linear
