module

public import NavierStokes.Spaces.Domain
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metric estimates for a smooth immersion

A strictly differentiable immersion is locally comparable in distance
to its tangent map, with factor arbitrarily close to one. Euclidean
Hausdorff measures of the two images therefore have the corresponding
power bounds. No global bound on the inverse derivative is needed.
-/

@[expose] public section

namespace NavierStokes.Area

open Set Filter Topology MeasureTheory Module
open scoped ContDiff NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {F G : E → Point d} {s : Set E} {x : E}

theorem density_eq_sqrt (A : E →L[ℝ] Point d) :
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    A.toLinearMap.normDet = Real.sqrt ((A.adjoint.comp A).det) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h : A.toLinearMap.normDet ^ 2 = (A.adjoint.comp A).det := by
    simpa using A.normDet_sq
  dsimp only
  rw [← h, Real.sqrt_sq A.toLinearMap.normDet_nonneg]

theorem continuous_density :
    Continuous (fun A : E →L[ℝ] Point d => A.toLinearMap.normDet) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simp_rw [density_eq_sqrt]
  exact (ContinuousLinearMap.continuous_det.comp
    (ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id)).sqrt

theorem density_pos {A : E →L[ℝ] Point d} (ha : Function.Injective A) :
    0 < A.toLinearMap.normDet :=
  lt_of_le_of_ne A.toLinearMap.normDet_nonneg fun h =>
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr ha)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem image_le_of_dist (n : ℕ) (r : ℝ≥0) (hg : InjOn G s)
    (h : ∀ a ∈ s, ∀ b ∈ s, dist (F a) (F b) ≤ r * dist (G a) (G b)) :
    μHE[n] (F '' s) ≤ (r : ℝ≥0∞)^n * μHE[n] (G '' s) := by
  have hl : LipschitzOnWith r (F ∘ Function.invFunOn G s) (G '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simpa only [Function.comp_apply,hg.leftInvOn_invFunOn ha,hg.leftInvOn_invFunOn hb]
      using h a ha b hb
  have hm := hl.hausdorffMeasure_image_le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [image_comp, hg.invFunOn_image Subset.rfl, ENNReal.rpow_natCast] at hm
  simp only [Measure.euclideanHausdorffMeasure_def,smul_apply,Measure.nnreal_smul_coe_apply]
  rw [mul_left_comm ((r : ℝ≥0∞)^n)]
  exact mul_le_mul_right hm _

private theorem near_both {a b c r K ε : ℝ} (hr : 1 < r) (hε : ε * (r*K) = r-1)
    (hc : 0 ≤ c) (h : c ≤ ε * (K*b)) (h₁ : a-b ≤ c) (h₂ : b-a ≤ c) :
    a ≤ r*b ∧ b ≤ r*a := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hmul := mul_le_mul_of_nonneg_left h hr0
  have he := congrArg (· * b) hε
  constructor
  · linarith only [h₁, mul_le_mul_of_nonneg_right hr.le hc, hmul, he]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hr0, hmul, he]


theorem local_dist {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : E → B}
    {A : E →L[ℝ] B} (hf : HasStrictFDerivAt f A x)
    (ha : Function.Injective A) (r : ℝ≥0) (hr : 1 < r) :
    ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      dist (f a) (f b) ≤ r * dist (A a) (A b) ∧
      dist (A a) (A b) ≤ r * dist (f a) (f b) := by
  obtain ⟨K,hK,hk⟩ := A.toLinearMap.injective_iff_antilipschitz.mp ha
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := lt_trans zero_lt_one hr'
  let ε := ((r : ℝ) - 1) / ((r:ℝ) * (K:ℝ))
  have he : 0 < ε := div_pos (sub_pos.mpr hr') (mul_pos hr0 hK')
  obtain ⟨U,hu,W,hw,h⟩ := mem_nhds_prod_iff.mp (hf.isLittleO.bound he)
  refine ⟨U ∩ W, inter_mem hu hw, fun a ha' b hb' => ?_⟩
  have heq : ‖f a - f b - A (a-b)‖ ≤ ε * ‖a-b‖ :=
    h (show (a,b) ∈ U ×ˢ W from ⟨ha'.1,hb'.2⟩)
  rw [map_sub] at heq
  have hdist : dist a b ≤ K * dist (A a) (A b) := hk.le_mul_dist a b
  rw [dist_eq_norm,dist_eq_norm] at hdist
  have hε : ε * ((r:ℝ) * K) = (r:ℝ) - 1 := div_mul_cancel₀ _ (mul_pos hr0 hK').ne'
  have h₁ := norm_sub_norm_le (f a-f b) (A a-A b)
  have h₂ := norm_sub_norm_le (A a-A b) (f a-f b)
  rw [norm_sub_rev (A a-A b)] at h₂
  simp only [dist_eq_norm]
  exact near_both (a := ‖f a - f b‖) (b := ‖A a - A b‖) (c := ‖f a-f b - (A a-A b)‖) hr' hε (norm_nonneg _)
    (heq.trans (mul_le_mul_of_nonneg_left hdist he.le)) h₁ h₂

end NavierStokes.Area
