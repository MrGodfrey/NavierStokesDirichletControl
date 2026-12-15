module

public import NavierStokes.Spaces.AreaFormula
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration on a smooth embedded patch

The parameter map on the open domain is a measurable embedding. Pushing
forward the parameter volume weighted by the area density gives normalized
Euclidean Hausdorff measure on the image. Both the integral and the
integrability equivalence hold for arbitrary Banach-valued functions.
-/

@[expose] public section

namespace NavierStokes.Area

open Set Filter Topology MeasureTheory Module
open scoped ContDiff NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {d : ℕ} {F : E → Point d} {U : Set E}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem chart_embedding (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (hi : InjOn F U) :
    MeasurableEmbedding (U.domRestrict F) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact hs.continuousOn.measurableEmbedding ho.measurableSet hi

theorem map_area (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (hi : InjOn F U)
    (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ F x)) :
    Measure.map (U.domRestrict F)
      ((volume.withDensity (fun x => ENNReal.ofReal (jac F x))).comap Subtype.val) =
      μHE[finrank ℝ E].restrict (F '' U) := by
  have he := chart_embedding ho hs hi
  ext s hm
  rw [Measure.map_apply he.measurable hm, comap_subtype_coe_apply ho.measurableSet,
    withDensity_apply _ ((MeasurableEmbedding.subtype_coe ho.measurableSet).measurableSet_image.mpr
      (he.measurable hm)), Measure.restrict_apply hm]
  rw [← image_measure ho hs hi hd
    ((MeasurableEmbedding.subtype_coe ho.measurableSet).measurableSet_image.mpr
      (he.measurable hm)) (Subtype.coe_image_subset _ _)]
  have h : Subtype.val '' (U.domRestrict F ⁻¹' s) = F ⁻¹' s ∩ U := by
    rw [inter_comm]
    exact Subtype.image_preimage_coe U (F ⁻¹' s)
  rw [h,image_preimage_inter]

theorem jac_measurable (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) :
    AEMeasurable (fun x => (jac F x).toNNReal) (volume.restrict U) :=
  (continuous_real_toNNReal.comp_continuousOn (jac_cont ho hs)).aemeasurable ho.measurableSet

theorem integral_image (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (hi : InjOn F U)
    (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ F x)) (g : Point d → B) :
    (∫ y in F '' U, g y ∂μHE[finrank ℝ E]) =
      ∫ x in U, (fderiv ℝ F x).toLinearMap.normDet • g (F x) := by
  rw [← map_area ho hs hi hd, (chart_embedding ho hs hi).integral_map]
  simp only [Set.domRestrict_apply, ← Function.comp_apply (f := g), ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe ho.measurableSet).integral_map,
    map_comap_subtype_coe ho.measurableSet,
    setIntegral_withDensity_eq_setIntegral_smul₀ (jac_measurable ho hs) _ ho.measurableSet]
  congr with x
  rw [NNReal.smul_def, jac, Real.coe_toNNReal _ (LinearMap.normDet_nonneg _)]

theorem integrable_image_iff (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (hi : InjOn F U)
    (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ F x)) (g : Point d → B) :
    IntegrableOn g (F '' U) μHE[finrank ℝ E] ↔
      IntegrableOn (fun x => (fderiv ℝ F x).toLinearMap.normDet • g (F x)) U := by
  rw [IntegrableOn, ← map_area ho hs hi hd, (chart_embedding ho hs hi).integrable_map_iff]
  simp only [Set.domRestrict_eq, ← Function.comp_assoc, ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe ho.measurableSet).integrable_map_iff,
    map_comap_subtype_coe ho.measurableSet, restrict_withDensity ho.measurableSet,
    integrable_withDensity_iff_integrable_coe_smul₀ (jac_measurable ho hs)]
  simp only [jac, Real.coe_toNNReal _ (LinearMap.normDet_nonneg _), Function.comp_apply,
    IntegrableOn]

end NavierStokes.Area
