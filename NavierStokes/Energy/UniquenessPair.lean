module

public import NavierStokes.Energy.GraphTestStage
public import NavierStokes.Pressure.Pairing
import Mathlib.Tactic.Linarith

/-! # Pairing a weakly continuous path with a moving test

Only the dual primitive of the weak path is used. The increment is split
with the test frozen at one endpoint and the weak path at the other.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace NavierStokes.Energy

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a b : ℝ} {F : ℝ → ℝ} {R : ℝ → StrongDual ℝ X} {W u : ℝ → H}
  {w : ℝ → X}

theorem ac_moving_test (hab : a ≤ b) (hR : AbsolutelyContinuousOnInterval R a b)
    (hW : AbsolutelyContinuousOnInterval W a b) (hw : ContinuousOn w (Icc a b))
    {N : ℝ} (hu : ∀ s ∈ Icc a b, ‖u s‖ ≤ N)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      F s - F t = -(R s - R t) (w t) + ⟪u s, W s - W t⟫) :
    AbsolutelyContinuousOnInterval F a b := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  unfold AbsolutelyContinuousOnInterval at hR hW ⊢
  have hh := (hR.const_mul M).add (hW.const_mul N)
  rw [mul_zero,mul_zero,add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun i => Finset.sum_nonneg fun j _ => dist_nonneg) ?_ hh
  rw [eventually_inf_principal]
  filter_upwards with S hS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hs,ht⟩ := hS.1 i hi
  rw [uIcc_of_le hab] at hs ht
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,h _ hs _ ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg,mul_comm]
    exact ((R _ - R _).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _ ht) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu _ hs) (norm_nonneg _))

theorem deriv_moving_test {t : ℝ} (ht : t ∈ Ioo a b)
    {r : StrongDual ℝ X} {v : H} (hR : HasDerivAt R r t) (hW : HasDerivAt W v t)
    {N : ℝ} (hu : ∀ s ∈ Icc a b, ‖u s‖ ≤ N)
    (hc : ContinuousOn (fun s => ⟪u s,v⟫) (Icc a b))
    (h : ∀ s ∈ Icc a b, F s - F t = -(R s - R t) (w t) + ⟪u s, W s - W t⟫) :
    HasDerivAt F (-r (w t) + ⟪u t,v⟫) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hR hW ⊢
  have hn := Icc_mem_nhds ht.1 ht.2
  have he : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc a b := mem_nhdsWithin_of_mem_nhds hn
  have hz : Tendsto (fun s => ⟪u s, slope W t s - v⟫) (𝓝[≠] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun s => N * ‖slope W t s - v‖) _ _ from ?_)
    · filter_upwards [he] with s hs
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu _ hs) (norm_nonneg _))
    · simpa using (hW.sub_const v).norm.const_mul N
  have hp := (hc.continuousAt hn).continuousWithinAt (s := {t}ᶜ)
  have hr : Tendsto (fun s => slope R t s (w t)) (𝓝[≠] t) (𝓝 (r (w t))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (w t)).continuous.tendsto r).comp hR
  have hh := hr.neg.add (hp.tendsto.add hz)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [he] with s hs
  simp only [slope_def_module, h s hs, inner_sub_right, inner_smul_right,
    smul_apply, smul_eq_mul, mul_add, mul_neg]
  ring

end NavierStokes.Energy
