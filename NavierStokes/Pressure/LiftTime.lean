module

public import NavierStokes.Pressure.LiftWeak
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The weak derivative of the affine lift

The scalar product of a test with the lift is continuous at the switch.
Applying the fundamental theorem on each side cancels the two occurrences
of the value at the switch. No endpoint convention for the speed affects
this identity.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {h T : ℝ} (w : D.VGraph) (y : D.gradientGraph (Point d))

theorem lift_hasDerivAt (hh : 0 < h) {t : ℝ} (ht : 0 < t) (hne : t ≠ h) :
    HasDerivAt (Domain.liftPath (D.VEmbed w) y.val.fst h) (liftSpeed w y h t) t := by
  rcases lt_or_gt_of_ne hne with hr | hr
  · rw [liftSpeed, indicator_of_mem (show t ∈ Ioo 0 h from ⟨ht,hr⟩)]
    have h' := ((hasDerivAt_id' t).smul_const (h⁻¹ • (y.val.fst - D.VEmbed w))).const_add
      (D.VEmbed w)
    rw [one_smul] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with s hs
    exact Domain.liftPath_ramp _ _ hh (le_of_lt hs)
  · rw [liftSpeed, indicator_of_notMem (show t ∉ Ioo 0 h from fun h' => hr.not_ge h'.2.le)]
    apply (hasDerivAt_const t y.val.fst).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with s hs
    exact Domain.liftPath_hold _ _ hh (le_of_lt hs)

variable {φ : ℝ → D.VGraph}

def liftProductRate (h : ℝ) (φ : ℝ → D.VGraph) (t : ℝ) : ℝ :=
  ⟪D.VEmbed (φ t), liftSpeed w y h t⟫ +
    ⟪D.VEmbed (deriv φ t), Domain.liftPath (D.VEmbed w) y.val.fst h t⟫

theorem liftSpeed_pair_interval (h : ℝ) (hφ : Continuous φ) (a b : ℝ) :
    IntervalIntegrable (fun t => ⟪D.VEmbed (φ t), liftSpeed w y h t⟫) volume a b := by
  let g := fun t => ⟪D.VEmbed (φ t), h⁻¹ • (y.val.fst - D.VEmbed w)⟫
  have hg : Continuous g := (D.VEmbed.continuous.comp hφ).inner continuous_const
  have he : (fun t => ⟪D.VEmbed (φ t), liftSpeed w y h t⟫) = (Ioo 0 h).indicator g := by
    funext t
    by_cases ht : t ∈ Ioo 0 h
    · rw [liftSpeed, indicator_of_mem ht, indicator_of_mem ht]
    · rw [liftSpeed, indicator_of_notMem ht, indicator_of_notMem ht, inner_zero_right]
  rw [he, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (hg.intervalIntegrable a b)).indicator measurableSet_Ioo

theorem liftProductRate_interval (h : ℝ) (hφ : ContDiff ℝ ∞ φ) (a b : ℝ) :
    IntervalIntegrable (liftProductRate w y h φ) volume a b :=
  (liftSpeed_pair_interval w y h hφ.continuous a b).add
    (((D.VEmbed.continuous.comp (hφ.continuous_deriv (by simp))).inner
      (Domain.continuous_liftPath (D.VEmbed w) y.val.fst h)).intervalIntegrable a b)

theorem liftProductRate_deriv (hh : 0 < h) (hφ : ContDiff ℝ ∞ φ) {t : ℝ}
    (ht : 0 < t) (hne : t ≠ h) :
    HasDerivAt (fun r => ⟪D.VEmbed (φ r), Domain.liftPath (D.VEmbed w) y.val.fst h r⟫)
      (liftProductRate w y h φ t) t :=
  HasDerivAt.inner ℝ (D.VEmbed.hasFDerivAt.comp_hasDerivAt t
    (hφ.differentiable (by simp) t).hasDerivAt) (lift_hasDerivAt w y hh ht hne)

theorem liftProductRate_zero (hh : 0 < h) (hT : h ≤ T) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo 0 T) :
    (∫ t, liftProductRate w y h φ t ∂timeMeasure 0 T) = 0 := by
  let g := fun r => ⟪D.VEmbed (φ r), Domain.liftPath (D.VEmbed w) y.val.fst h r⟫
  have hg : Continuous g :=
    (D.VEmbed.continuous.comp hφ.continuous).inner (Domain.continuous_liftPath _ _ _)
  have i₁ := liftProductRate_interval w y h hφ 0 h
  have i₂ := liftProductRate_interval w y h hφ h T
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hg.continuousOn
    (fun t ht => liftProductRate_deriv w y hh hφ ht.1 ht.2.ne) i₁
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hg.continuousOn
    (fun t ht => liftProductRate_deriv w y hh hφ (hh.trans ht.1) ht.1.ne') i₂
  have h₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hs ht).1.false)
  have hT' : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hs ht).2.false)
  rw [timeMeasure, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hh.le.trans hT),
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, h₁, h₂]
  simp [g,h₀,hT']

end
end NavierStokes.Pressure
