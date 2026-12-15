module

public import NavierStokes.Potential.Coefficient
public import NavierStokes.Spaces.AreaMetric
import Mathlib.Tactic.Positivity

/-!
# Bounded pullback in L² by a domain-preserving smooth bijection
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {D : Domain d}

structure Reparam (D : Domain d) where
  f : Point d → Point d
  g : Point d → Point d
  smooth : ContDiff ℝ ∞ f
  back : ContDiff ℝ ∞ g
  left : Function.LeftInverse g f
  right : Function.RightInverse g f
  bij : BijOn f D.carrier D.carrier

namespace Reparam

variable (A : D.Reparam)

def symm : D.Reparam :=
  ⟨A.g,A.f,A.back,A.smooth,A.right,A.left,A.bij.symm ⟨fun x _ => A.right x,fun x _ => A.left x⟩⟩

theorem map_bound : ∃ C : ℝ≥0, Measure.map A.f D.bulk ≤ (C : ℝ≥0∞)^d • D.bulk := by
  obtain ⟨r,hr⟩ := D.bounded.subset_closedBall (0 : Point d)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Point d) r).exists_bound_of_continuousOn
    (A.back.continuous_fderiv (by simp)).continuousOn
  have h (x) (hx : x ∈ D.carrier) (z) (hz : z ∈ D.carrier) :
      dist x z ≤ (C.toNNReal : ℝ) * dist (A.f x) (A.f z) := by
    have hl := (convex_closedBall (0 : Point d) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => A.back.differentiable (by simp) y) hC (hr (A.bij.mapsTo hz)) (hr (A.bij.mapsTo hx))
    rw [A.left,A.left] at hl
    rw [dist_eq_norm,dist_eq_norm]
    exact hl.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  refine ⟨C.toNNReal,Measure.le_iff.mpr fun s hs => ?_⟩
  rw [Measure.map_apply A.smooth.continuous.measurable hs,smul_apply]
  unfold bulk
  rw [Measure.restrict_apply' D.isOpen.measurableSet,Measure.restrict_apply' D.isOpen.measurableSet]
  let t := A.f ⁻¹' s ∩ D.carrier
  have he := Area.image_le_of_dist (F := id) d C.toNNReal
    (A.left.injective.injOn (s := t)) (fun x hx y hy => h x hx.2 y hy.2)
  rw [image_id,EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at he
  have hsub : A.f '' t ⊆ s ∩ D.carrier :=
    image_subset_iff.mpr fun x hx => ⟨hx.1,A.bij.mapsTo hx.2⟩
  exact he.trans (mul_le_mul_right (measure_mono hsub) _)

theorem quasi : QuasiMeasurePreserving A.f D.bulk D.bulk := by
  obtain ⟨C,hC⟩ := A.map_bound
  refine ⟨A.smooth.continuous.aemeasurable,fun s hs => ?_⟩
  exact nonpos_iff_eq_zero.mp ((hC s).trans (by simp [hs]))

theorem pull_mem (u : D.Bulk ℝ) : MemLp (⇑u ∘ A.f) 2 D.bulk := by
  obtain ⟨C,hC⟩ := A.map_bound
  exact (((Lp.memLp u).smul_measure (by simp)).mono_measure hC).comp_of_map
    A.smooth.continuous.aemeasurable

def pullLinear : D.Bulk ℝ →ₗ[ℝ] D.Bulk ℝ where
  toFun u := (A.pull_mem u).toLp _
  map_add' u v := by
    apply Lp.ext
    exact (A.pull_mem _).coeFn_toLp.trans ((A.quasi.ae_eq_comp (Lp.coeFn_add u v)).trans
      ((Lp.coeFn_add _ _).trans ((A.pull_mem u).coeFn_toLp.add (A.pull_mem v).coeFn_toLp)).symm)
  map_smul' c u := by
    apply Lp.ext
    refine (A.pull_mem _).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [A.quasi.ae (Lp.coeFn_smul c u),(A.pull_mem u).coeFn_toLp] with x hx he
    simp [Function.comp_apply,hx,he]

theorem pullLinear_ae (u : D.Bulk ℝ) : ⇑(A.pullLinear u) =ᵐ[D.bulk] ⇑u ∘ A.f :=
  (A.pull_mem u).coeFn_toLp

def pull : D.Bulk ℝ →L[ℝ] D.Bulk ℝ :=
  A.pullLinear.mkContinuousOfExistsBound (by
    obtain ⟨C,hC⟩ := A.map_bound
    refine ⟨Real.sqrt ((C:ℝ)^d),fun u => ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),l2_norm_sq,l2_norm_sq]
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
    have hc := hi.smul_measure (c := (C:ℝ≥0∞)^d) (by simp)
    have h := integral_mono_measure hC (Eventually.of_forall fun _ => sq_nonneg _) hc
    rw [integral_map A.smooth.continuous.aemeasurable (hc.mono_measure hC).aestronglyMeasurable,
      integral_smul_measure,ENNReal.toReal_pow,ENNReal.coe_toReal,smul_eq_mul] at h
    refine (le_of_eq (integral_congr_ae ?_)).trans h
    filter_upwards [A.pullLinear_ae u] with x hx
    rw [hx]
    rfl)

theorem pull_ae (u : D.Bulk ℝ) : ⇑(A.pull u) =ᵐ[D.bulk] ⇑u ∘ A.f := A.pullLinear_ae u

theorem pull_symm (u : D.Bulk ℝ) : A.pull (A.symm.pull u) = u := by
  apply Lp.ext
  refine (A.pull_ae _).trans ?_
  filter_upwards [A.quasi.ae (A.symm.pull_ae u)] with x hx
  exact hx.trans (congrArg u (A.left x))

end Reparam
end
end NavierStokes.Domain
