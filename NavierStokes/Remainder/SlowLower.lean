module

public import NavierStokes.Remainder.SlowGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The low-order part of a differentiated Lie bracket -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {A W : Point d → Point d} {v : D.VGraph}
  {M : ℝ}

theorem spatialBound.second (h : D.spatialBound 2 A M) (hA : ContDiff ℝ ∞ A)
    {x : Point d} (hx : x ∈ D.carrier) : ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M := by
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,
    ← iteratedFDerivWithin_eq_iteratedFDeriv D.uniqueDiffOn_closure
      (hA.contDiffAt.of_le (by simp)) (subset_closure hx)]
  exact h 2 le_rfl x (subset_closure hx)

private theorem lieLower_point (h : D.spatialBound 2 A M) (hA : ContDiff ℝ ∞ A)
    (W : Point d → Point d) (i : Fin d) {x : Point d} (hx : x ∈ D.carrier) :
    ‖lieLower A W i x‖ ≤ M * ((∑ j, ‖fderiv ℝ W x (axis j)‖) +
      ‖fderiv ℝ W x (axis i)‖ + ‖W x‖) := by
  have ha := h.derivative hx
  have hM := (norm_nonneg _).trans ha
  have h₁ : ‖fderiv ℝ A x (axis i)‖ ≤ M := by
    refine ((fderiv ℝ A x).le_opNorm _).trans ?_
    rwa [axis_norm,mul_one]
  have h₂ : ‖fderiv ℝ (fderiv ℝ A) x (W x) (axis i)‖ ≤ M * ‖W x‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [axis_norm,mul_one]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h.second hA hx) (norm_nonneg _))
  unfold lieLower
  rw [mul_add,mul_add,mul_comm M (∑ j, ‖fderiv ℝ W x (axis j)‖)]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (opNorm_le_sum_axis _) h₁ (norm_nonneg _) (by positivity)))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ha
        (norm_nonneg _))))) h₂)

private def scalarNorm (u : D.Velocity) : D.Bulk ℝ := (Lp.memLp u).norm.toLp _

private theorem scalarNorm_ae (u : D.Velocity) :
    ⇑(scalarNorm u) =ᵐ[D.bulk] fun x => ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp

private theorem scalarNorm_norm (u : D.Velocity) : ‖scalarNorm u‖ = ‖u‖ := by
  rw [scalarNorm,Lp.norm_toLp,eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable,Lp.norm_def]

theorem gradient_column_le (v : D.VGraph) (i : Fin d) : ‖v.val.snd i‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le v.val.snd i).trans (WithLp.norm_snd_le _ v.val)

theorem lieLower_bound (h : D.spatialBound 2 A M) (hA : ContDiff ℝ ∞ A)
    (hM : 0 ≤ M) (hv : D.Represents v.val W) (i : Fin d)
    {u : D.Velocity} (hu : ⇑u =ᵐ[D.bulk] lieLower A W i) :
    ‖u‖ ≤ M * ((d+2:ℝ)*‖v‖) := by
  let G := fun j => scalarNorm (v.val.snd j)
  let S := (∑ j, G j) + G i
  let R := S + scalarNorm (D.VEmbed v)
  have hr : ‖R‖ ≤ (d+2:ℝ)*‖v‖ := by
    have hg (j) : ‖G j‖ ≤ ‖v‖ := (scalarNorm_norm _).trans_le (gradient_column_le v j)
    have hs : ‖∑ j, G j‖ ≤ d * ‖v‖ := by
      simpa using (norm_sum_le Finset.univ G).trans (Finset.sum_le_sum fun j _ => hg j)
    have h₁ := (norm_add_le _ (G i)).trans (add_le_add hs (hg i))
    have h₂ := (norm_add_le S _).trans (add_le_add h₁
      ((scalarNorm_norm _).trans_le (D.VEmbed_norm_le v)))
    unfold R S
    unfold S at h₂
    linarith only [h₂]
  refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (g := R) ?_)
    (mul_le_mul_of_nonneg_left hr hM)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,hu,
    Lp.coeFn_add S (scalarNorm (D.VEmbed v)),Lp.coeFn_add (∑ j, G j) (G i),
    Lp.coeFn_finsetSum Finset.univ G,ae_all_iff.mpr fun j => scalarNorm_ae (v.val.snd j),
    scalarNorm_ae (D.VEmbed v),hv.2.1,ae_all_iff.mpr hv.2.2]
    with x hx he hr' hs hg hg' hv' hw hw'
  have hrx : R x = (∑ j, ‖fderiv ℝ W x (axis j)‖) + ‖fderiv ℝ W x (axis i)‖ + ‖W x‖ := by
    change S x = _ at hs
    change R x = _ at hr'
    rw [hr',Pi.add_apply,hs,Pi.add_apply,hg,Finset.sum_apply,hv']
    simp only [G,hg',hw',VEmbed_apply,hw]
  rw [he]
  exact (lieLower_point h hA W i hx).trans
    (mul_le_mul_of_nonneg_left (hrx.symm.trans_le (Real.le_norm_self _)) hM)

end NavierStokes.Domain
