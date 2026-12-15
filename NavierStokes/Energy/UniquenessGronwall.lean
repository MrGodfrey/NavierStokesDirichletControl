module

public import NavierStokes.Energy.GalerkinForcing
import Mathlib.Tactic.Linarith

/-! # Integral Gronwall at zero initial error, without continuity of the error -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
namespace NavierStokes.Energy

theorem zero_error {a b C : ℝ} {E : ℝ → ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hi : IntegrableOn E (Ioo a b))
    (h : ∀ t ∈ Icc a b, E t ≤ C * ∫ s in Ioc a t, E s) :
    ∀ t ∈ Icc a b, E t ≤ 0 := by
  let P := fun t => ∫ s in a..t, E s
  let F := fun t : ℝ => Real.exp (-C * t)
  have hP : IntervalIntegrable E volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hi
  have hF : ContDiff ℝ 1 F := (contDiff_const.mul contDiff_id).exp
  have hG : AbsolutelyContinuousOnInterval (F * P) a b :=
    hF.contDiffOn.absolutelyContinuousOnInterval.mul (Galerkin.primitive_ac hP)
  intro t ht
  have hneg : (∫ s in Ioo a t, deriv (F * P) s) ≤ 0 := by
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hP.ae_hasDerivAt_integral] with s hs hm
    have hm' : s ∈ Icc a b := ⟨hm.1.le,hm.2.le.trans ht.2⟩
    have hp : HasDerivAt P (E s) s := hs (Icc_subset_uIcc hm') a left_mem_uIcc
    have hf : HasDerivAt F (F s * -C) s := by
      simpa [F] using ((hasDerivAt_id' s).const_mul (-C)).exp
    rw [(hf.mul hp).deriv]
    have hle : E s ≤ C * P s := by
      unfold P
      rw [intervalIntegral.integral_of_le hm.1.le]
      exact h s hm'
    change F s * -C * P s + F s * E s ≤ 0
    have hpos : 0 ≤ F s := (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left hle hpos]
  have hft := (hG.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.1,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hft
  rw [hft,Pi.mul_apply,Pi.mul_apply,show P a = 0 by simp [P],mul_zero,sub_zero] at hneg
  have hp := nonpos_of_mul_nonpos_right hneg (show 0 < F t from Real.exp_pos _)
  refine (h t ht).trans (mul_nonpos_of_nonneg_of_nonpos hC ?_)
  rwa [← intervalIntegral.integral_of_le ht.1]

end NavierStokes.Energy
