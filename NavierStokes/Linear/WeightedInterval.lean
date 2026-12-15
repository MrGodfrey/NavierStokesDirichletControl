module

public import NavierStokes.Linear.WeightedFactors
public import NavierStokes.Linear.WeightedTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted energy bound on compact interior intervals

Integrate the differential inequalities from an interior zero of
both cutoffs. There are no estimates on the size of the form
derivative at either time endpoint.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace NavierStokes.Linear.Weighted

open Observability

variable {U W D W₁ D₁ : ℝ → ℝ} {K L κ δ a b l t : ℝ}

def mass (κ L l : ℝ) (U : ℝ → ℝ) (t : ℝ) := theta κ L l t * radius κ l t ^ 3 * U t

theorem mass_cont (κ L : ℝ) (hu : ContinuousOn U (Icc 0 l)) :
    ContinuousOn (mass κ L l U) (Ioo 0 l) := by
  intro t ht
  have h : ContinuousAt (radius κ l) t := (q_deriv _ ht).continuousAt
  exact (((theta_deriv κ L ht).continuousAt.mul (h.pow 3)).continuousWithinAt.mul
    (hu.mono Ioo_subset_Icc_self t ht))

theorem mass_nonneg (hκ : 1 ≤ κ) (L : ℝ) (ht : t ∈ Ioo 0 l) (hu : 0 ≤ U t) :
    0 ≤ mass κ L l U t :=
  mul_nonneg (mul_nonneg (theta_pos ..).le
    (pow_nonneg (zero_le_one.trans (radius_lower hκ ht)) _)) hu

theorem mass_integrable (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hu : ContinuousOn U (Icc 0 l))
    (hn : ∀ t ∈ Ioo 0 l, 0 ≤ U t) :
    IntegrableOn (mass κ L l U) (Ioc 0 l) := by
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hi : IntegrableOn U (Ioo 0 l) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine (hi.const_mul (bound L 3)).mono_nonneg
    ((mass_cont κ L hu).aestronglyMeasurable measurableSet_Ioo) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using mass_nonneg hκ L ht (hn t ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hr := zero_le_one.trans (radius_lower hκ ht)
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (X_bounds hL hr hz).1 3)
      (theta_pos κ L l t).le).trans (mass_bounds hL hr hz).2) (hn t ht)

theorem mass_integral_nonneg (hκ : 1 ≤ κ) (L : ℝ) (hn : ∀ t ∈ Ioo 0 l, 0 ≤ U t) :
    0 ≤ ∫ t in Ioc 0 l, mass κ L l U t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_nonneg measurableSet_Ioo (fun t ht => mass_nonneg hκ L ht (hn t ht))

def total (W D W₁ D₁ : ℝ → ℝ) (t : ℝ) := W t + D t + W₁ t + D₁ t

def flux (a κ L l : ℝ) (W W₁ : ℝ → ℝ) (t : ℝ) :=
  first a κ L l t * W t + second a κ L l t * W₁ t

namespace Pair

variable (h : Pair K l U W D W₁ D₁)

include h

theorem total_cont : ContinuousOn (total W D W₁ D₁) (Ioo 0 l) :=
  ((h.form.add h.diss).add h.form₁).add h.diss₁

theorem total_nonneg (ht : t ∈ Ioo 0 l) : 0 ≤ total W D W₁ D₁ t :=
  add_nonneg (add_nonneg (add_nonneg (h.base t ht).form (h.base t ht).diss)
    (h.next t ht).form) (h.next t ht).diss

theorem flux_deriv (hκ : 1 ≤ κ) (a L : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (flux a κ L l W W₁)
      ((deriv (first a κ L l) t*W t + first a κ L l t*deriv W t) +
       (deriv (second a κ L l) t*W₁ t + second a κ L l t*deriv W₁ t)) t := by
  have hz := isOpen_Ioo.mem_nhds ht
  exact (((first_deriv hκ a L ht).differentiableAt.hasDerivAt).mul
    (h.diff.differentiableAt hz).hasDerivAt).add
    (((second_deriv hκ a L ht).differentiableAt.hasDerivAt).mul
      (h.diff₁.differentiableAt hz).hasDerivAt)

theorem flux_bound (hK : 1 ≤ K) (hδ : 0 < δ) (hsmall : (K+1)*δ ≤ 1/4)
    (hκ : threshold K L δ ≤ κ) (hl : l ≤ 1) (ht : t ∈ Ioo 0 l) (ha : 0 < a) (hat : a ≤ t) :
    deriv (flux a κ L l W W₁) t ≤
      K*δ*Weighted.mass κ L l U t - 1/4*second a κ L l t*total W D W₁ D₁ t := by
  have hp := first_factor hK hδ hκ hl ht ha hat
  have hq := second_factor hK hδ hκ hl ht ha hat
  rw [(h.flux_deriv (one_of_threshold hκ) a L ht).deriv]
  exact le_sub_iff_add_le.mpr (combine (h.base t ht) (h.next t ht) hK hδ.le hsmall
    hp hq (hq.le hK))

theorem compact (hK : 1 ≤ K) (hδ : 0 < δ) (hsmall : (K+1)*δ ≤ 1/4)
    (hκ : threshold K L δ ≤ κ) (hl : l ≤ 1) (hab : a ≤ b) (hs : Icc a b ⊆ Ioo 0 l) :
    (∫ t in Ioc a b, 1/4*second a κ L l t*total W D W₁ D₁ t) ≤
      K*δ*(∫ t in Ioc a b, Weighted.mass κ L l U t) := by
  have hk := one_of_threshold hκ
  have ha := (hs (left_mem_Icc.mpr hab)).1
  have hb := hs (right_mem_Icc.mpr hab)
  have hp := first_factor hK hδ hκ hl hb ha hab
  have hq := second_factor hK hδ hκ hl hb ha hab
  have he : flux a κ L l W W₁ a = 0 := by
    simp [flux,first,second,cut,div_self ha.ne']
  have hn : 0 ≤ flux a κ L l W W₁ b :=
    add_nonneg (mul_nonneg hp.pos (h.base b hb).form) (mul_nonneg hq.pos (h.next b hb).form)
  have hc : ContinuousOn (flux a κ L l W W₁) (Icc a b) :=
    fun t ht => (h.flux_deriv hk a L (hs ht)).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun t => K*δ*Weighted.mass κ L l U t) (Icc a b) :=
    ((mass_cont κ L h.mass).mono hs).integrableOn_Icc.const_mul _
  have hj : IntegrableOn (fun t => 1/4*second a κ L l t*total W D W₁ D₁ t) (Icc a b) := by
    have hq' : ContinuousOn (second a κ L l) (Icc a b) :=
      fun t ht => (second_deriv hk a L (hs ht)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hq').mul (h.total_cont.mono hs)).integrableOn_Icc
  have H := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc
    (g' := deriv (flux a κ L l W W₁))
    (fun t ht => (h.flux_deriv hk a L (hs (Ioo_subset_Icc_self ht))).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (hi.sub hj) (fun t ht => h.flux_bound hK hδ hsmall hκ hl (hs (Ioo_subset_Icc_self ht)) ha ht.1.le)
  simp only [Pi.sub_apply] at H
  rw [he,sub_zero,intervalIntegral.integral_of_le hab,
    integral_sub (hi.mono_set Ioc_subset_Icc_self) (hj.mono_set Ioc_subset_Icc_self),
    integral_const_mul] at H
  exact sub_nonneg.mp (hn.trans H)

end Pair

end NavierStokes.Linear.Weighted
