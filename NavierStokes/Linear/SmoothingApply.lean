module

public import NavierStokes.Linear.SmoothingKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Kernel averages on restricted measures -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    {σ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} [CompactSpace K]
open Metric

theorem compact (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    (hσ : 0 < σ) : HasCompactSupport (k σ : X → ℝ) :=
  (isCompact_closedBall (0:X) σ).of_isClosed_subset (isClosed_tsupport _) (support X hσ)

theorem bounded (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    (hσ : 0 < σ) : ∃ C, ∀ x : X, ‖k σ x‖ ≤ C :=
  (compact X hσ).exists_bound_of_continuous (smooth σ).continuous

omit [IsFiniteMeasure μ] in
theorem row (hσ : 0 < σ) (hm : μ ≤ volume) (x : X) :
    (∫ y, k σ (x-y) ∂μ) ≤ 1 := by
  have hi : Integrable (fun y => k σ (x-y)) volume := ((smooth (X := X) σ).continuous.integrable_of_hasCompactSupport
    (compact X hσ)).comp_sub_left x
  exact (integral_mono_measure hm (ae_of_all _ fun y => nonneg hσ (x-y)) hi).trans_eq
    ((integral_sub_left_eq_self _ _ _).trans (mass X hσ))

def avg (σ : ℝ) (u : Lp E 2 μ) (x : X) : E := ∫ y, k σ (x-y) • u y ∂μ

theorem weighted (hσ : 0 < σ) (u : Lp E 2 μ) (x : X) :
    Integrable (fun y => k σ (x-y) • u y) μ := by
  obtain ⟨C,hC⟩ := bounded X hσ
  exact ((Lp.memLp u).integrable (by norm_num)).bdd_smul C
    (((smooth σ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun _ => hC _)

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem avg_smooth (u : Lp E 2 μ) (hK : ∀ᵐ x ∂μ, x ∈ K) (σ : ℝ) :
    ContDiff ℝ ∞ (avg σ u) := by
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun x y : X => k σ (x-y))) :=
    (smooth σ).comp (contDiff_fst.sub contDiff_snd)
  have he : avg σ u = fun x => evalMap E hK (Potential.slice K ht x) u :=
    funext fun x => (evalMap_eq u ht x hK).symm
  rw [he]
  exact ((evalMap E hK).contDiff.comp (Potential.slice_smooth ht)).clm_apply contDiff_const

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem avg_mem (u : Lp E 2 μ) (hK : ∀ᵐ x ∂μ, x ∈ K) (σ : ℝ) :
    MemLp (avg σ u) 2 μ := by
  have hc := (avg_smooth u hK σ).continuous
  obtain ⟨C,hC⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (hK.mono hC)

def average (hK : ∀ᵐ x ∂μ, x ∈ K) (σ : ℝ) (u : Lp E 2 μ) : Lp E 2 μ :=
  (avg_mem u hK σ).toLp _

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem average_ae (hK : ∀ᵐ x ∂μ, x ∈ K) (σ : ℝ) (u : Lp E 2 μ) :
    ⇑(average hK σ u) =ᵐ[μ] avg σ u := (avg_mem u hK σ).coeFn_toLp

theorem jensen (hσ : 0 < σ) (hm : μ ≤ volume) (u : Lp E 2 μ) (x : X) :
    ‖avg σ u x‖^2 ≤ ∫ y, k σ (x-y) * ‖u y‖^2 ∂μ := by
  let a := ‖avg σ u x‖
  have hn : 0 ≤ a := norm_nonneg _
  have h := mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm (fun y => k σ (x-y) • u y) (μ := μ))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)
  change 2 * a * a ≤ _ at h
  rw [← integral_const_mul] at h
  obtain ⟨C,hC⟩ := bounded X hσ
  have hw : Continuous (fun y => k σ (x-y)) := (smooth σ).continuous.comp
    (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => k σ (x-y)) μ :=
    Integrable.mono' (integrable_const C) hw.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
  have hs := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hq := hs.bdd_mul hw.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
  have he : 2 * a * a ≤ ∫ y, k σ (x-y) * ‖u y‖^2 + k σ (x-y) * a^2 ∂μ := by
    refine h.trans (integral_mono ((weighted hσ u x).norm.const_mul _)
      (hq.add (hi.mul_const _)) fun y => ?_)
    rw [norm_smul,Real.norm_of_nonneg (nonneg hσ _)]
    linarith only [mul_nonneg (nonneg hσ (x-y)) (sq_nonneg (a-‖u y‖))]
  rw [integral_add hq (hi.mul_const _),integral_mul_const] at he
  change a^2 ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right (row hσ hm x) (sq_nonneg a)]

theorem average_le (hK : ∀ᵐ x ∂μ, x ∈ K) (hσ : 0 < σ) (hm : μ ≤ volume)
    (u : Lp E 2 μ) : ‖average hK σ u‖ ≤ ‖u‖ := by
  obtain ⟨C,hC⟩ := bounded X hσ
  have hs := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hw : Continuous (fun z : X × X => k σ (z.1-z.2)) := (smooth σ).continuous.comp
    (continuous_fst.sub continuous_snd)
  have hi := (hs.comp_snd μ).bdd_mul hw.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
  have ht := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (average hK σ u))).mp (Lp.memLp _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),l2_norm_sq,l2_norm_sq]
  refine le_trans (b := ∫ x, ∫ y, k σ (x-y) * ‖u y‖^2 ∂μ ∂μ)
    (integral_mono_ae ht hi.integral_prod_left ?_) ?_
  · filter_upwards [average_ae hK σ u] with x hx
    rw [hx]
    exact jensen hσ hm u x
  · rw [integral_integral_swap hi]
    refine integral_mono hi.integral_prod_right hs fun y => ?_
    rw [integral_mul_const]
    have hb : (∫ x, k σ (x-y) ∂μ) ≤ 1 := by
      simp_rw [show ∀ x : X, k σ (x-y) = k σ (y-x) from fun x => by rw [← even σ (x-y),neg_sub]]
      exact row hσ hm y
    exact mul_le_of_le_one_left (sq_nonneg _) hb

end Smoothing
end NavierStokes.Linear
