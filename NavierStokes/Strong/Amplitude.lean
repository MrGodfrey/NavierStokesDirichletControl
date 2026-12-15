module

public import NavierStokes.Strong.Terminal
import Mathlib.Tactic.Positivity

/-! # Pointwise amplitudes of a smooth control and its physical load -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Pressure
variable {n : ℕ} {D : Domain n} {F : NavierStokes.Force n} {a b s K : ℝ}
    {e : Point n} {ζ : SpaceTime n → ℝ}

theorem body_le (D : Domain n) (hf : Continuous F)
    (hab : a ≤ b) (hK : 0 ≤ K)
    (h : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, ‖F (t,x)‖ ≤ K) :
    ‖body D hf a b‖ ≤ K * Real.sqrt (D.bulk.real univ) * Real.sqrt (b-a) := by
  let c := K * Real.sqrt (D.bulk.real univ)
  have hc : 0 ≤ c := mul_nonneg hK (Real.sqrt_nonneg _)
  rw [← norm_const hab hc]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [body_ae D hf a b,Lp.coeFn_const 2 (timeMeasure a b) c,
    ae_restrict_mem measurableSet_Ioo] with t ht he hm
  rw [ht,he,Function.const_apply,Real.norm_of_nonneg hc]
  have hk : ‖Lp.const 2 D.bulk K‖ = c := by
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),Real.norm_of_nonneg hK]
    unfold c
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hk]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [bodySlice_ae D hf t,Lp.coeFn_const 2 D.bulk K,ae_restrict_mem D.isOpen.measurableSet]
    with x hx he' hm'
  rw [hx,he',Function.const_apply,Real.norm_of_nonneg hK]
  exact h t hm x hm'

theorem scalar_le (D : Domain n) (he : ‖e‖ = 1) (hf : Continuous (scalarForce e ζ))
    (hab : a ≤ b) (hK : 0 ≤ K) (h : ∀ q : SpaceTime n, q.1 ∈ Ioo a b → ‖ζ q‖ ≤ K) :
    ‖body D hf a b‖ ≤ K * Real.sqrt (D.bulk.real univ) * Real.sqrt (b-a) := by
  refine body_le D hf hab hK fun t ht x _ => ?_
  rw [scalarForce,norm_smul,he,mul_one]
  exact h (t,x) ht

theorem switch_off (D : Domain n) (hf : Continuous F)
    (h : ∀ t ∈ Ioo s b, ∀ x ∈ D.carrier, F (t,x) = 0) :
    ∀ᵐ t ∂timeMeasure s b, bodySlice D hf t = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply Lp.ext
  filter_upwards [bodySlice_ae D hf t,Lp.coeFn_zero (Point n) 2 D.bulk,ae_restrict_mem D.isOpen.measurableSet]
    with x hx he hm
  exact hx.trans ((h t ht x hm).trans he.symm)

end NavierStokes.Strong
