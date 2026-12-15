module

public import NavierStokes.Stress.Cone
public import NavierStokes.Stress.JetSurface

/-!
# Uniform approximation of boundary gradients and wall moments

We take the uniform norm of the tangential gradient, the derivative part
of the C¹ trace norm. Constants disappear before separation. The control
space A carries no norm and the trace-gradient map only needs linearity.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set MeasureTheory Topology

variable {A E : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closure_of_dual (T : A →ₗ[ℝ] E) (g : E)
    (h : ∀ l : E →L[ℝ] ℝ, (∀ a, l (T a) = 0) → l g = 0) :
    g ∈ closure (Set.range T) := by
  by_contra hn
  obtain ⟨l, r, hl, hr⟩ := geometric_hahn_banach_point_closed
    T.range.convex.closure isClosed_closure hn
  have zero (a) : l (T a) = 0 := by
    by_contra ha
    have hlt := hr ((r / l (T a)) • T a)
      (subset_closure (T.range.smul_mem _ (LinearMap.mem_range.mpr ⟨a, rfl⟩)))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha] at hlt
    exact lt_irrefl _ hlt
  have hz := hr 0 (subset_closure T.range.zero_mem)
  rw [map_zero] at hz
  rw [h l zero] at hl
  exact (lt_irrefl _ (hl.trans hz))

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]

abbrev WallGradient (S : Type*) [TopologicalSpace S] := C(S, Point 3)

/-- Leading moment paired against a rigid motion whose normal component is k. -/
def wallMoment (k : C(S, ℝ)) (g : WallGradient S) : ℝ :=
  -(1/4 : ℝ) * ∫ x, k x * ‖g x‖ ^ 2 ∂μ

theorem continuous_wallMoment (k : C(S, ℝ)) : Continuous (wallMoment μ k) := by
  unfold wallMoment
  apply continuous_const.mul
  refine continuous_iff_continuousAt.mpr fun g => ?_
  refine continuousAt_of_dominated (bound := fun _ => ‖k‖ * (‖g‖ + 1)^2) ?_ ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun f =>
      (k.continuous.mul (f.continuous.norm.pow 2)).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖g‖))] with f hf
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_pow, norm_norm]
    exact mul_le_mul (k.norm_coe_le_norm x)
      (pow_le_pow_left₀ (norm_nonneg _) ((f.norm_coe_le_norm x).trans hf.le) 2)
      (sq_nonneg _) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun x =>
      (continuous_const.mul ((continuous_eval_const x).norm.pow 2)).continuousAt

theorem wallMoment_neg [μ.IsOpenPosMeasure] (k : C(S, ℝ)) (g : WallGradient S)
    (hs : ∀ x, g x ≠ 0 → 0 < k x) (hn : ∃ x, g x ≠ 0) : wallMoment μ k g < 0 := by
  obtain ⟨x, hx⟩ := hn
  have hc := k.continuous.mul (g.continuous.norm.pow 2)
  apply mul_neg_of_neg_of_pos (by norm_num : -(1/4 : ℝ) < 0)
  refine integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    (mul_ne_zero (hs x hx).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  intro y
  by_cases hy : g y = 0
  · simp [hy]
  · exact mul_nonneg (hs y hy).le (sq_nonneg _)

theorem negative_of_closure (k : C(S, ℝ)) (T : A →ₗ[ℝ] WallGradient S) (g : WallGradient S)
    (hc : g ∈ closure (Set.range T)) (hn : wallMoment μ k g < 0) :
    ∃ a, wallMoment μ k (T a) < 0 := by
  obtain ⟨_, h, a, rfl⟩ := mem_closure_iff.mp hc _ (isOpen_lt
    (continuous_wallMoment μ k) (continuous_const (y := (0 : ℝ)))) hn
  exact ⟨a, h⟩

end
end NavierStokes.Stress.External
