module

public import NavierStokes.Remainder.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From integrated form control to an endpoint estimate

Multiply by the time elapsed from b−ρ. If the interval is shorter,
the vanishing initial data annihilate the extra endpoint term. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


variable {Y : ℝ → ℝ} {ρ A F : ℝ}

theorem ac_average (hab : a ≤ b) (hρ : 0 < ρ) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (ha : b-ρ ≤ a) (hz : (a-(b-ρ))*Y a = 0)
    (he : AbsolutelyContinuousOnInterval Y a b) (hn : ∀ t ∈ Icc a b, 0 ≤ Y t)
    (h : ∀ᵐ t ∂timeMeasure a b, ρ * deriv Y t ≤ F + A * Y t) :
    ρ * Y b ≤ (1+A) * (∫ t in a..b, Y t) + ρ*F := by
  let W := fun t => t - (b-ρ)
  have hw : ContDiff ℝ 1 W := contDiff_id.sub contDiff_const
  have hZ := hw.contDiffOn.absolutelyContinuousOnInterval.mul he
  have hi : IntervalIntegrable Y volume a b := he.continuousOn.intervalIntegrable
  have hg : IntervalIntegrable (fun t => (1+A)*Y t) volume a b := hi.const_mul _
  have hd : deriv (W*Y) ≤ᵐ[volume.restrict (Icc a b)] fun t => (1+A)*Y t + F := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,h,ae_restrict_of_ae he.ae_differentiableAt]
      with t ht hs hm
    have ht' := Ioo_subset_Icc_self ht
    have hf : HasDerivAt W 1 t := (hasDerivAt_id' t).sub_const _
    rw [(hf.mul (hm (Icc_subset_uIcc ht')).hasDerivAt).deriv]
    have h₁ : 0 ≤ W t := sub_nonneg.mpr (ha.trans ht'.1)
    have h₂ : W t ≤ ρ := by unfold W; linarith only [ht'.2]
    have h₃ : 0 ≤ F + A * Y t := add_nonneg hF (mul_nonneg hA (hn t ht'))
    have h₄ : W t * deriv Y t ≤ F + A*Y t := by
      apply (mul_le_mul_iff_right₀ hρ).mp
      linarith only [mul_le_mul_of_nonneg_left hs h₁,mul_le_mul_of_nonneg_right h₂ h₃]
    linarith only [h₄]
  have hle := intervalIntegral.integral_mono_ae_restrict hab hZ.intervalIntegrable_deriv
    (hg.add intervalIntegrable_const) hd
  rw [hZ.integral_deriv_eq_sub,Pi.mul_apply,Pi.mul_apply,show W a*Y a = 0 from hz,
    show W b = ρ by unfold W; ring,sub_zero,
    intervalIntegral.integral_add hg intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hle
  exact hle.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by linarith only [ha] : b-a ≤ ρ) hF) _)

theorem average_from_zero (hab : a ≤ b) (hρ : 0 < ρ) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hz : Y a = 0) (he : AbsolutelyContinuousOnInterval Y a b)
    (hn : ∀ t ∈ Icc a b, 0 ≤ Y t)
    (h : ∀ᵐ t ∂timeMeasure a b, ρ * deriv Y t ≤ F + A * Y t) :
    ρ * Y b ≤ (1+A) * (∫ t in a..b, Y t) + ρ*F := by
  let c := max a (b-ρ)
  have hca : a ≤ c := le_max_left ..
  have hcb : c ≤ b := max_le hab (sub_le_self _ hρ.le)
  have hc : (c-(b-ρ))*Y c = 0 := by
    rcases max_choice a (b-ρ) with h'|h'
    · rw [show c = a from h',hz,mul_zero]
    · rw [show c = b-ρ from h',sub_self,zero_mul]
  have hle := ac_average hcb hρ hA hF (le_max_right ..) hc
    (he.mono (uIcc_subset_uIcc_right (Icc_subset_uIcc (show c ∈ Icc a b from ⟨hca,hcb⟩))))
    (fun _ ht => hn _ (Icc_subset_Icc hca le_rfl ht)) (ae_mono (timeMeasure_mono hca le_rfl) h)
  apply hle.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_interval hca hcb le_rfl _ he.continuousOn.intervalIntegrable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hn _ (Ioc_subset_Icc_self ht)

end NavierStokes.Remainder
