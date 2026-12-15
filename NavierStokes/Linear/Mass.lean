module

public import NavierStokes.Linear.Existence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous energy and dissipation from a mass-space initial bound
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

open Stokes Energy

theorem energy_scalar {a b M : ℝ} {E G : ℝ → ℝ} (hab : a ≤ b)
    (he : AbsolutelyContinuousOnInterval E a b) (hg : ContinuousOn G (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ G t)
    (h : ∀ᵐ t ∂timeMeasure a b, HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ M^2 * E t - G t) :
    E b + (∫ r in a..b, G r) ≤ Real.exp (M^2*(b-a)) * E a := by
  let F (t : ℝ) := Real.exp (M^2*(b-t))
  let P (t : ℝ) := ∫ r in a..t, G r
  have hF : ContDiff ℝ 1 F :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).exp
  have hG : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hP : AbsolutelyContinuousOnInterval P a b := Galerkin.primitive_ac hG
  have hY := (hF.contDiffOn.absolutelyContinuousOnInterval.mul he).add hP
  have hder : ∀ᵐ t ∂timeMeasure a b, deriv (F*E+P) t ≤ 0 := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h,hG.ae_hasDerivAt_integral]
      with t ht hp hm
    have hm' := Ioo_subset_Icc_self hm
    have hf : HasDerivAt F (F t * -(M^2)) t := by
      simpa only [F,mul_neg,mul_one] using
        (((hasDerivAt_id' t).const_sub b).const_mul (M^2)).exp
    have hr : HasDerivAt P (G t) t := hp (Icc_subset_uIcc hm') a left_mem_uIcc
    rw [((hf.mul (ht hm).1).add hr).deriv]
    have h₁ : 1 ≤ F t := Real.one_le_exp (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hm.2.le))
    have h₂ := mul_le_mul_of_nonneg_left (ht hm).2 (zero_le_one.trans h₁)
    have h₃ := le_mul_of_one_le_left (hn t hm') h₁
    linarith only [h₂,h₃]
  have hle := integral_nonpos_of_ae hder
  have hft := hY.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hft
  rw [hft,Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,show P a = 0 by simp [P],
    show F b = 1 by simp [F],one_mul,add_zero] at hle
  exact sub_nonpos.mp hle

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t M : ℝ} {x : V} {d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}

omit [CompleteSpace H] in
theorem Solution.restrict {f : ℝ → H} (h : Solution i B a b x f w d)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) : Solution i B s t (w s) f w d :=
  h.strong.restrict ha hst hb

theorem Solution.mass_energy (h : Solution i B a b x 0 w d) (hab : a ≤ b)
    (hB : ∀ r ∈ Icc a b, ‖B r‖ ≤ M) :
    ‖i (w b)‖^2 + (∫ r in a..b, ‖w r‖^2) ≤ Real.exp (M^2*(b-a)) * ‖i x‖^2 := by
  rw [← h.strong.initial]
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h.strong.ac hab)
  have he : AbsolutelyContinuousOnInterval (fun r => ‖i (w r)‖ ^ 2) a b := by
    simpa only [sq,Function.comp_def,Pi.mul_def] using hn.mul hn
  apply energy_scalar hab he (h.strong.continuous.norm.pow 2) (fun _ _ => sq_nonneg _)
  filter_upwards [h.strong.derivative hab,h.strong.equation,ae_restrict_mem measurableSet_Ioo]
    with r hd ht hr
  have h₁ := ht (w r)
  rw [rhs,Pi.zero_apply,zero_add,real_inner_self_eq_norm_sq] at h₁
  have h₂ := real_inner_le_norm (i (w r)) (B r (w r))
  have h₃ := (B r).le_opNorm (w r)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (hB r (Ioo_subset_Icc_self hr)) (norm_nonneg _))
  have h₅ := h₂.trans (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
  have hd' := hd.norm_sq
  simp only [Function.comp_def] at hd'
  refine ⟨hd'.differentiableAt.hasDerivAt,?_⟩
  rw [hd'.deriv,Pi.pow_apply]
  nlinarith only [h₁,h₅,sq_nonneg (M*‖i (w r)‖-‖w r‖)]

theorem Solution.mass_bound (h : Solution i B a b x 0 w d)
    (hB : ∀ r ∈ Icc a b, ‖B r‖ ≤ M)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) :
    ‖i (w t)‖^2 ≤ Real.exp (M^2*(b-a)) * ‖i (w s)‖^2 := by
  have he := (h.restrict ha hst hb).mass_energy hst
    (fun r hr => hB r (Icc_subset_Icc ha hb hr))
  refine (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst
    (fun r _ => sq_nonneg ‖w r‖))).trans (he.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub hb ha) (sq_nonneg _))) (sq_nonneg _)

end NavierStokes.Linear
