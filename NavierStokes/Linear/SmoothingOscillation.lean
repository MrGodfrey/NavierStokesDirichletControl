module

public import NavierStokes.Linear.SmoothingStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Repeated integration by parts for nonzero temporal frequencies -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {a b ν R δ : ℝ} {f : ℝ → ℝ}

theorem osc_ibp (_hab : a ≤ b) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo a b)
    (ν θ : ℝ) :
    ν * (∫ t in a..b, f t * Real.cos (ν*t+θ)) =
      -(∫ t in a..b, deriv f t * Real.cos (ν*t+(θ-Real.pi/2))) := by
  have hc : Continuous (fun t => Real.cos (ν*t+θ) * ν) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
      continuous_const
  have hd (t : ℝ) : HasDerivAt (fun x => Real.sin (ν*x+θ)) (Real.cos (ν*t+θ) * ν) t := by
    simpa using (((hasDerivAt_id' t).const_mul ν).add_const θ).sin
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
    (fun t _ => hd t) ((hf.continuous_deriv (by simp)).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have ha : f a = 0 := by
    by_contra hn
    exact (lt_irrefl a) (hs (subset_tsupport _ hn)).1
  have hb : f b = 0 := by
    by_contra hn
    exact (lt_irrefl b) (hs (subset_tsupport _ hn)).2
  simp only [ha,hb,zero_mul,sub_zero,zero_sub,← mul_assoc] at he
  rw [intervalIntegral.integral_mul_const,mul_comm] at he
  simp_rw [← add_sub_assoc,Real.cos_sub_pi_div_two]
  exact he

theorem osc_bound (hab : a ≤ b) (hl : b-a ≤ 1) (hν : ν ≠ 0) (hR : 0 ≤ R)
    (k : ℕ) (θ : ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo a b)
    (hb : ∀ t ∈ Ioo a b, |iteratedDeriv k f t| ≤ R) :
    |∫ t in a..b, f t * Real.cos (ν*t+θ)| ≤ |ν|⁻¹ ^ k * R := by
  induction k generalizing f θ with
  | zero =>
    rw [pow_zero,one_mul,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_).trans ?_
    · intro t ht
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs,abs_mul]
      by_cases h : t ∈ Ioo a b
      · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (by simpa using hb t h)
      have he : f t = 0 := by
        by_contra hn
        exact h (hs (subset_tsupport _ hn))
      simpa [he] using hR
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_of_le_one_right hR hl
  | succ k ih =>
    have h := ih (θ-Real.pi/2) (ContDiff.deriv' (hf.of_le (by simp))) (tsupport_deriv_subset.trans hs)
      (by rwa [iteratedDeriv_succ'] at hb)
    rw [pow_succ',mul_assoc,le_inv_mul_iff₀ (abs_pos.mpr hν),← abs_mul,osc_ibp hab hf hs,abs_neg]
    exact h

theorem osc_scale (hab : a ≤ b) (hl : b-a ≤ 1) (hν : 1 ≤ |ν| * δ^2) (hR : 0 ≤ R)
    (k : ℕ) (θ : ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo a b)
    (hb : ∀ t ∈ Ioo a b, |iteratedDeriv k f t| ≤ R) :
    |∫ t, f t * Real.cos (ν*t+θ) ∂timeMeasure a b| ≤ δ^(2*k) * R := by
  have hn : ν ≠ 0 := by rintro rfl; norm_num at hν
  have he : |ν|⁻¹ ≤ δ^2 := by
    rw [← one_div,div_le_iff₀ (abs_pos.mpr hn),mul_comm]
    exact hν
  rw [timeMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab,pow_mul]
  exact (osc_bound hab hl hn hR k θ hf hs hb).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) hR)

end Smoothing
end NavierStokes.Linear
