module

public import NavierStokes.Linear.Control

/-!
# Multiplication by an observation set on a Bochner L² space
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {S : Set α}

def maskLinear (μ : Measure α) (hS : MeasurableSet S) :
    Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun u := ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _
  map_add' u v := by
    apply Lp.ext
    refine ((Lp.memLp (u+v)).indicator hS.nullMeasurableSet).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq hS).mp
      (ae_restrict_of_ae (Lp.coeFn_add u v))).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact (EventuallyEq.of_eq (S.indicator_add u v)).trans
      (((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp.add
        ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp).symm
  map_smul' c u := by
    apply Lp.ext
    refine ((Lp.memLp (c • u)).indicator hS.nullMeasurableSet).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq hS).mp
      (ae_restrict_of_ae (Lp.coeFn_smul c u))).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    exact (EventuallyEq.of_eq (S.indicator_const_smul c u)).trans
      (((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp.fun_comp (c • ·)).symm

theorem mask_bound (hS : MeasurableSet S) (u : Lp E 2 μ) :
    ‖maskLinear μ hS u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp] with t ht
  change ‖(((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _) t‖ ≤ _
  rw [ht]
  by_cases h : t ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

def mask (μ : Measure α) (hS : MeasurableSet S) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (maskLinear μ hS).mkContinuous 1 fun u => (mask_bound hS u).trans_eq (one_mul _).symm

theorem mask_ae (hS : MeasurableSet S) (u : Lp E 2 μ) :
    ⇑(mask μ hS u) =ᵐ[μ] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

theorem mask_norm (hS : MeasurableSet S) (u : Lp E 2 μ) :
    ‖mask μ hS u‖ ^ 2 = ∫ x in S, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [mask_ae hS u] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  by_cases h : x ∈ S <;> simp [h]

variable [CompleteSpace E]

theorem mask_adjoint (μ : Measure α) (hS : MeasurableSet S) :
    ContinuousLinearMap.adjoint (mask (E := E) μ hS) = mask μ hS := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae hS u,mask_ae hS v] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ S <;> simp [h]

end NavierStokes.Linear
