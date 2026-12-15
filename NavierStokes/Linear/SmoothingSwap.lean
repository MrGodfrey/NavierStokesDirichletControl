module

public import NavierStokes.Linear.SmoothingApply

/-! # Moving a kernel average to the test function -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} [CompactSpace K]

theorem swap (hσ : 0 < σ) (u v : Lp E 2 μ) :
    (∫ x, ⟪avg σ u x,v x⟫ ∂μ) = ∫ y, ⟪u y,avg σ v y⟫ ∂μ := by
  obtain ⟨C,hC⟩ := bounded X hσ
  have hu := (Lp.memLp u).integrable (by norm_num)
  have hv := (Lp.memLp v).integrable (by norm_num)
  have hi : Integrable (fun z : X × X => ⟪v z.1,u z.2⟫) (μ.prod μ) := by
    refine (hv.norm.mul_prod hu.norm).mono'
      ((hv.comp_fst μ).aestronglyMeasurable.inner (hu.comp_snd μ).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => norm_inner_le_norm (𝕜 := ℝ) _ _
  have hw : Continuous (fun z : X × X => k σ (z.1-z.2)) :=
    (smooth σ).continuous.comp (continuous_fst.sub continuous_snd)
  have h := hi.bdd_mul hw.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
  refine Eq.trans (b := ∫ x, ∫ y, k σ (x-y) * ⟪v x,u y⟫ ∂μ ∂μ) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_comm,avg,← integral_inner (weighted hσ u x)]
    simp only [real_inner_smul_right]
  · rw [integral_integral_swap h]
    apply integral_congr_ae
    filter_upwards with y
    rw [avg,← integral_inner (weighted hσ v y)]
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_smul_right,real_inner_comm (v x),← even σ (x-y),neg_sub]

theorem average_adjoint (hK : ∀ᵐ x ∂μ, x ∈ K) (hσ : 0 < σ) (u v : Lp E 2 μ) :
    ⟪average hK σ u,v⟫ = ⟪u,average hK σ v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((swap hσ u v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [average_ae hK σ u] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [average_ae hK σ v] with x hx
    rw [hx]

end Smoothing
end NavierStokes.Linear
