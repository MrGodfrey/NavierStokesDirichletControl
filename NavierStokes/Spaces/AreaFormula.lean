module

public import NavierStokes.Spaces.AreaGlue
public import NavierStokes.Spaces.AreaMetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Area of an injective smooth immersion

For arbitrary measurable subsets of the chart, compare the Hausdorff
area with the integral of the norm determinant. Both inequalities hold
locally with factor r^(n+1) for every r > 1, hence globally with factor 1.
-/

@[expose] public section

namespace NavierStokes.Area

open Set Filter Topology MeasureTheory Module
open scoped ContDiff NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {d : ℕ} {F : E → Point d} {s U : Set E} {x : E}

noncomputable def jac (F : E → Point d) (x : E) := (fderiv ℝ F x).toLinearMap.normDet

omit [MeasurableSpace E] [BorelSpace E] in
theorem jac_cont (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) : ContinuousOn (jac F) U :=
  continuous_density.comp_continuousOn (hs.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn

private theorem bound_integral {f g : E → ℝ} (r : ℝ≥0)
    (hm : MeasurableSet s) (h : ∀ y ∈ s, f y ≤ r * g y) :
    (∫⁻ y in s, ENNReal.ofReal (f y)) ≤ r * (∫⁻ y in s, ENNReal.ofReal (g y)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' hm
  intro y hy
  simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg r),ENNReal.ofReal_coe_nnreal]
    using ENNReal.ofReal_le_ofReal (h y hy)

private theorem combine (n : ℕ) (r : ℝ≥0∞) {a b c : ℝ≥0∞}
    (hab : a ≤ r^n * b) (hba : b ≤ r^n * a) (hbc : b ≤ r * c) (hcb : c ≤ r * b) :
    a ≤ r^(n+1) * c ∧ c ≤ r^(n+1) * a := by
  constructor
  · rw [pow_succ,mul_assoc]
    exact hab.trans (mul_le_mul_right hbc _)
  · rw [pow_succ',mul_assoc]
    exact hcb.trans (mul_le_mul_right hba _)

theorem local_area (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U)
    (hi : InjOn F U) (hd : ∀ y ∈ U, Function.Injective (fderiv ℝ F y))
    (hx : x ∈ U) (r : ℝ≥0) (hr : 1 < r) :
    ∃ V ∈ 𝓝 x, ∀ t ⊆ V, MeasurableSet t →
      μHE[finrank ℝ E] (F '' t) ≤ (r:ℝ≥0∞)^(finrank ℝ E+1) *
        (∫⁻ y in t, ENNReal.ofReal (jac F y)) ∧
      (∫⁻ y in t, ENNReal.ofReal (jac F y)) ≤ (r:ℝ≥0∞)^(finrank ℝ E+1) *
        μHE[finrank ℝ E] (F '' t) := by
  let A := fderiv ℝ F x
  have hn := ho.mem_nhds hx
  have hf : HasStrictFDerivAt F A x := (hs.contDiffAt hn).hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨V,hv,h⟩ := local_dist hf (hd x hx) r hr
  have hj : 0 < jac F x := density_pos (hd x hx)
  have hlt := lt_mul_of_one_lt_left hj (show 1 < (r:ℝ) by exact_mod_cast hr)
  have hc := (jac_cont ho hs).continuousAt hn
  have h₁ : ∀ᶠ y in 𝓝 x, jac F y < r * jac F x := hc.eventually (gt_mem_nhds hlt)
  have h₂ : ∀ᶠ y in 𝓝 x, jac F x < r * jac F y :=
    (hc.const_mul (r:ℝ)).eventually (lt_mem_nhds hlt)
  refine ⟨V ∩ U ∩ {y | jac F y < r * jac F x ∧ jac F x < r * jac F y},
    inter_mem (inter_mem hv hn) (h₁.and h₂), fun t ht hm => ?_⟩
  have hsub : t ⊆ U := fun y hy => (ht hy).1.2
  have hlin : μHE[finrank ℝ E] (A '' t) =
      ∫⁻ _ in t, ENNReal.ofReal (jac F x) := by
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume t
  apply combine _ _ (b := μHE[finrank ℝ E] (A '' t))
  · exact image_le_of_dist _ _ (hd x hx).injOn (fun a ha b hb =>
      (h a (ht ha).1.1 b (ht hb).1.1).1)
  · exact image_le_of_dist _ _ (hi.mono hsub) (fun a ha b hb =>
      (h a (ht ha).1.1 b (ht hb).1.1).2)
  · rw [hlin]
    exact bound_integral r hm (fun y hy => (ht hy).2.2.le)
  · rw [hlin]
    exact bound_integral r hm (fun y hy => (ht hy).2.1.le)

theorem image_measure (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U)
    (hi : InjOn F U) (hd : ∀ y ∈ U, Function.Injective (fderiv ℝ F y))
    (hm : MeasurableSet s) (hu : s ⊆ U) :
    μHE[finrank ℝ E] (F '' s) = ∫⁻ y in s, ENNReal.ofReal (jac F y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h (r : ℝ≥0) (hr : 1 < r) :=
    glue volume μHE[finrank ℝ E] (fun y => ENNReal.ofReal (jac F y)) hm
      (hs.continuousOn.mono hu) (hi.mono hu) ((r:ℝ≥0∞)^(finrank ℝ E+1))
      (by
        intro x hx
        obtain ⟨V,hv,he⟩ := local_area ho hs hi hd (hu hx) r hr
        exact ⟨V,hv,fun t ht => he t (ht.trans inter_subset_left)⟩)
  exact le_antisymm (remove_factor (finrank ℝ E+1) (fun r hr => (h r hr).1))
    (remove_factor (finrank ℝ E+1) (fun r hr => (h r hr).2))

end NavierStokes.Area
