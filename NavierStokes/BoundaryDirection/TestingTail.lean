module

public import NavierStokes.Remainder.Form
public import NavierStokes.Linear.Mass
public import NavierStokes.Strong.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothing a nonlinear difference on the uncontrolled final interval -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

variable {a b M : ℝ}

open Remainder Strong

section Generic

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {N : V →L[ℝ] H →L[ℝ] H} {L : ℝ → V →L[ℝ] H}
    {x : V} {w : ℝ → V} {e g : ℝ → H} {K : ℝ}

private theorem tail_dissipation (hw : Evolution i N L a b x 0 w e g) (hab : a ≤ b)
    (hM : ∀ r ∈ Icc a b, ‖L r‖ ≤ M)
    (hz : ∀ᵐ r ∂timeMeasure a b, ⟪i (w r),N (w r) (g r)⟫ = 0) :
    (∫ r in a..b, ‖w r‖^2) ≤ Real.exp (M^2*(b-a)) * ‖i (w a)‖^2 := by
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hw.stokes.ac hab)
  have he : AbsolutelyContinuousOnInterval (fun r => ‖i (w r)‖ ^ 2) a b := by
    simpa only [sq,Function.comp_def,Pi.mul_def] using hn.mul hn
  refine (le_add_of_nonneg_left (sq_nonneg ‖i (w b)‖)).trans
    (Linear.energy_scalar hab he (hw.continuous.norm.pow 2) (fun _ _ => sq_nonneg _) ?_)
  filter_upwards [hw.stokes.derivative hab,hw.stokes.equation,hw.equation,hz,
    ae_restrict_mem measurableSet_Ioo] with r hd ht heq hz' hr
  have h₁ := ht (w r)
  rw [Pi.add_apply,heq,Pi.zero_apply,zero_add,inner_sub_right,hz',sub_zero,
    real_inner_self_eq_norm_sq] at h₁
  have h₂ := (real_inner_le_norm (i (w r)) (L r (w r))).trans
    (mul_le_mul_of_nonneg_left (((L r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM r (Ioo_subset_Icc_self hr)) (norm_nonneg _))) (norm_nonneg _))
  have hd' := hd.norm_sq
  simp only [Function.comp_def] at hd'
  refine ⟨hd'.differentiableAt.hasDerivAt,?_⟩
  rw [hd'.deriv]
  nlinarith only [h₁,h₂,sq_nonneg (M*‖i (w r)‖-‖w r‖)]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem tail_rate {y : V} {u z : H} {A : V →L[ℝ] H}
    (he : u + z = A y - N y z) (ha : ‖A‖ ≤ M)
    (hn : ‖N y z‖ ≤ (1/2)*‖z‖ + K*‖y‖) :
    2 * ⟪u,z⟫ ≤ (2*(M+K))^2 * ‖y‖^2 := by
  have h₁ := (real_inner_le_norm (A y) z).trans
    (mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _))
  have h₂ := (real_inner_le_norm (-(N y z)) z).trans
    (mul_le_mul_of_nonneg_right ((norm_neg _).trans_le hn) (norm_nonneg _))
  rw [inner_neg_left] at h₂
  rw [eq_sub_iff_add_eq.mpr he,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith only [h₁,h₂,sq_nonneg (‖z‖-(M+K)*‖y‖),sq_nonneg ((M+K)*‖y‖)]

private theorem tail_growth (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hw : Evolution i N L a b x 0 w e g) (hab : a ≤ b)
    (hM : ∀ r ∈ Icc a b, ‖L r‖ ≤ M)
    (hn : ∀ᵐ r ∂timeMeasure a b, ‖N (w r) (g r)‖ ≤ (1/2)*‖g r‖ + K*‖w r‖) :
    ‖w b‖^2 ≤ Real.exp ((2*(M+K))^2*(b-a)) * ‖w a‖^2 := by
  have h : ‖w b‖^2 + (∫ _r in a..b, (0:ℝ)) ≤
      Real.exp ((2*(M+K))^2*(b-a)) * ‖w a‖^2 := by
    refine Linear.energy_scalar hab (hw.form_ac hc hi hab) continuousOn_const
      (fun _ _ => le_rfl) ?_
    filter_upwards [hw.form_rate hc hi hab,hw.equation,hn,ae_restrict_mem measurableSet_Ioo]
      with r hr he hnr hm
    refine ⟨hr.differentiableAt.hasDerivAt,?_⟩
    rw [hr.deriv,sub_zero]
    rw [Pi.zero_apply,zero_add] at he
    exact tail_rate he (hM _ (Ioo_subset_Icc_self hm)) hnr
  simpa using h

theorem tail_smoothing (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hw : Evolution i N L a b x 0 w e g) (hab : a ≤ b) (hl : b-a ≤ 1)
    (hM : ∀ r ∈ Icc a b, ‖L r‖ ≤ M)
    (hz : ∀ᵐ r ∂timeMeasure a b, ⟪i (w r),N (w r) (g r)⟫ = 0)
    (hn : ∀ᵐ r ∂timeMeasure a b, ‖N (w r) (g r)‖ ≤ (1/2)*‖g r‖ + K*‖w r‖) :
    (b-a) * ‖w b‖^2 ≤
      Real.exp ((2*(M+K))^2) * (Real.exp (M^2) * ‖i (w a)‖^2) := by
  let F := Real.exp ((2*(M+K))^2)
  have hf : 0 ≤ F := (Real.exp_pos _).le
  have ht (r) (hr : r ∈ Icc a b) : ‖w b‖^2 ≤ F * ‖w r‖^2 := by
    have hu := tail_growth hc hi (hw.restrict hr.1 hr.2 le_rfl) hr.2
      (fun t ht => hM t (Icc_subset_Icc hr.1 le_rfl ht)) (ae_mono (timeMeasure_mono hr.1 le_rfl) hn)
    exact hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (sq_nonneg _) (by linarith [hr.1]))) (sq_nonneg _))
  have hI := (hw.continuous.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := ‖w b‖^2))
    (hI.const_mul F) ht
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((tail_dissipation hw hab hM hz).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (sq_nonneg _) hl)) (sq_nonneg _))) hf)

end Generic
end NavierStokes.BoundaryDirection
