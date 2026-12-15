module

public import NavierStokes.Layers.CollarProfile
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smooth primitives at positive infinity from integrable jet bounds -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ContinuousMultilinearMap
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ → E → G}

/-- A single integrable majorant for each order, uniform in the base point. -/
structure DominatedProfile (F : ℝ → E → G) : Prop where
  smooth : ContDiff ℝ ∞ F.uncurry
  bound : ∀ n : ℕ, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ s, 0 < s → ∀ x,
    ‖iteratedFDeriv ℝ n F.uncurry (s,x)‖ ≤ g s

namespace DominatedProfile

variable (h : DominatedProfile F)

include h in
theorem integrable (x : E) : IntegrableOn (fun s => F s x) (Ioi 0) := by
  obtain ⟨g,hg,hb⟩ := h.bound 0
  have hc : Continuous (fun s => F s x) :=
    h.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))
  apply hg.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa using hb s hs x

include h in
theorem total_smooth : ContDiff ℝ ∞ (fun x => ∫ s in Ioi 0, F s x) := by
  choose g hg hb using h.bound
  let p := ftaylorSeries ℝ F.uncurry
  let q : E → ℝ → FormalMultilinearSeries ℝ E G :=
    fun x s n => (p (s,x) n).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ E)
  apply contDiffOn_univ.mp
  apply HasFTaylorSeriesUpToOn.contDiffOn (f' := fun x i =>
    ∫ s in Ioi 0, q x s i)
  apply hasFTaylorSeriesUpToOn_integral_of_le_bound
    (F := fun x s => F s x) (p := q) (bound := g) isOpen_univ
  · intro x _ i hi
    apply Continuous.aestronglyMeasurable
    exact (compContinuousLinearMapL _).continuous.comp
      ((h.smooth.continuous_iteratedFDeriv (by simp : (i : ℕ∞ω) ≤ ∞)).comp
        (continuous_id.prodMk (continuous_const (y := x))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro x _ i _
    apply (norm_compContinuousLinearMap_le _ _).trans
    have h₁ : ∏ _ : Fin i, ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
    exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans (hb _ _ hs _)
  · intro i _
    exact hg i
  · apply Eventually.of_forall
    intro s
    let a : E →ᴬ[ℝ] ℝ × E :=
      { toFun x := (s,x)
        linear := LinearMap.inr ℝ ℝ E
        map_vadd' x v := by simp
        cont := by fun_prop }
    apply ((h.smooth.ftaylorSeries.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap a).mono
    exact fun _ _ => mem_univ _

include h in
theorem finite_smooth : ContDiff ℝ ∞ (fun w : ℝ × E => ∫ s in (0:ℝ)..w.1, F s w.2) := by
  let G₁ := fun w : ℝ × E => fun s : ℝ => F (w.1*s) w.2
  have hF : ContDiff ℝ ∞ G₁.uncurry :=
    h.smooth.comp (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))
  have hI : ContDiff ℝ ∞ (fun w => ∫ s in Ioc (0:ℝ) 1, G₁ w s) :=
    ContDiff.parametric_integral (f := G₁) isCompact_Icc Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne hF
  have eq (w : ℝ × E) : (∫ s in (0:ℝ)..w.1, F s w.2) =
      w.1 • ∫ s in Ioc (0:ℝ) 1, G₁ w s := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero,mul_one,add_zero] using!
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun s => F s w.2) w.1 0).symm
  simp_rw [eq]
  exact contDiff_fst.smul hI

end DominatedProfile
end NavierStokes.Layers
