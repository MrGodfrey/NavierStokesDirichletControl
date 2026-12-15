module

public import NavierStokes.Linear.SmoothingSwap
import Mathlib.Tactic.Positivity

/-! # Translated kernels in the supremum norm -/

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
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [Nontrivial X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem projected (A : P →L[ℝ] X) (σ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (fun p y => k σ (A p-y))) :=
  (smooth σ).comp ((A.contDiff.comp contDiff_fst).sub contDiff_snd)

def profile (K : Set X) (A : P →L[ℝ] X) (σ : ℝ) : P → C(K,ℝ) :=
  Potential.slice K (projected A σ)

omit [Nontrivial X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem profile_smooth (A : P →L[ℝ] X) (σ : ℝ) :
    ContDiff ℝ ∞ (profile K A σ) := Potential.slice_smooth (projected A σ)

theorem profile_bound (A : P →L[ℝ] X) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Set X) [CompactSpace K], ∀ σ > 0, ∀ p : P,
      ‖iteratedFDeriv ℝ j (profile K A σ) p‖ ≤ C * σ⁻¹ ^ (Module.finrank ℝ X + j) := by
  obtain ⟨C,hC,hb⟩ := jet_bound X j
  refine ⟨C * ‖A‖^j,by positivity,fun K _ σ hσ p =>
    slice_bound (projected A σ) j p (by positivity) fun x _ => ?_⟩
  have hc : ContDiff ℝ ∞ (fun y : X => k σ (y-x)) :=
    (smooth σ).comp (contDiff_id.sub contDiff_const)
  change ‖iteratedFDeriv ℝ j ((fun y : X => k σ (y-x)) ∘ A) p‖ ≤ _
  rw [A.iteratedFDeriv_comp_right hc p (by simp),iteratedFDeriv_comp_sub]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hb σ hσ _) (by positivity)

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem avg_profile (hK : ∀ᵐ x ∂μ, x ∈ K) (A : P →L[ℝ] X) (u : Lp E 2 μ) :
    (fun p => avg σ u (A p)) = (evalMap E hK).flip u ∘ profile K A σ :=
  funext fun p => (evalMap_eq u (projected A σ) p hK).symm

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem avg_profile_bound (hK : ∀ᵐ x ∂μ, x ∈ K) (A : P →L[ℝ] X)
    (u : Lp E 2 μ) (j : ℕ) (σ : ℝ) (p : P) :
    ‖iteratedFDeriv ℝ j (fun p => avg σ u (A p)) p‖ ≤
      Real.sqrt (μ.real univ) * ‖u‖ * ‖iteratedFDeriv ℝ j (profile K A σ) p‖ := by
  rw [avg_profile hK]
  refine (((evalMap E hK).flip u).norm_iteratedFDeriv_comp_left
    (profile_smooth A σ).contDiffAt (by simp)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine ((evalMap E hK).flip u).opNorm_le_bound (by positivity) fun v => ?_
  rw [mul_right_comm]
  exact eval_bound hK v u

end Smoothing
end NavierStokes.Linear
