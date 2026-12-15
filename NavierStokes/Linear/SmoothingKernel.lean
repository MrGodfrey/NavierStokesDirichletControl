module

public import NavierStokes.Linear.SmoothingMap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Even kernels with quantitative derivative bounds -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Module Metric

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    {σ : ℝ}

def bump (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : ContDiffBump (0 : X) := ⟨1/2,1,by norm_num,by norm_num⟩

def k (σ : ℝ) (z : X) : ℝ :=
  (σ⁻¹)^finrank ℝ X • (bump X).normed volume (σ⁻¹ • z)

omit [Nontrivial X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem smooth (σ : ℝ) : ContDiff ℝ ∞ (k σ : X → ℝ) :=
  by
    let A : X →L[ℝ] X := σ⁻¹ • ContinuousLinearMap.id ℝ X
    have hs : ContDiff ℝ ∞ ((bump X).normed volume) := (bump X).contDiff_normed
    exact (contDiff_const (c := σ⁻¹^finrank ℝ X)).smul (hs.comp A.contDiff)

omit [Nontrivial X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem even (σ : ℝ) (x : X) : k σ (-x) = k σ x := by
  unfold k
  rw [smul_neg,ContDiffBump.normed_neg]

omit [Nontrivial X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem nonneg (hσ : 0 < σ) (x : X) : 0 ≤ k σ x :=
  mul_nonneg (by positivity) ((bump X).nonneg_normed _)

theorem mass (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    (hσ : 0 < σ) : (∫ x : X, k σ x) = 1 := by
  unfold k
  rw [integral_smul,Measure.integral_comp_inv_smul_of_nonneg _ _ hσ.le,
    ContDiffBump.integral_normed,smul_eq_mul,smul_eq_mul,mul_one,inv_pow,inv_mul_cancel₀ (by positivity)]

omit [Nontrivial X] in
theorem radius (hσ : 0 < σ) {x : X} (hx : k σ x ≠ 0) : ‖x‖ ≤ σ := by
  have h : (bump X).normed volume (σ⁻¹ • x) ≠ 0 := fun h => hx (by simp [k,h])
  have hm := subset_tsupport _ h
  rw [ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)] at hm
  change σ⁻¹ * ‖x‖ ≤ 1 at hm
  simpa using (inv_mul_le_iff₀ hσ).mp hm

theorem support (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    (hσ : 0 < σ) : tsupport (k σ : X → ℝ) ⊆ closedBall 0 σ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact radius hσ hx

theorem jet_bound (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Nontrivial X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ > 0, ∀ x : X,
      ‖iteratedFDeriv ℝ j (k σ) x‖ ≤ C * σ⁻¹ ^ (finrank ℝ X + j) := by
  let b := (bump X).normed volume
  have hc : HasCompactSupport b := (bump X).hasCompactSupport_normed
  have hs : ContDiff ℝ ∞ b := (bump X).contDiff_normed
  obtain ⟨C,hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun σ hσ x => ?_⟩
  let A : X →L[ℝ] X := σ⁻¹ • ContinuousLinearMap.id ℝ X
  have he : (k σ : X → ℝ) = (σ⁻¹^finrank ℝ X) • (b ∘ A) := rfl
  rw [he,iteratedFDeriv_const_smul_apply ((hs.comp A.contDiff).of_le
    (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt,norm_smul,Real.norm_of_nonneg (by positivity),
    A.iteratedFDeriv_comp_right hs x (by simp)]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    show ‖A‖ = σ⁻¹ by simp [A,norm_smul,Real.norm_of_nonneg hσ.le],pow_add]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC _) (by positivity)) (by positivity)

end Smoothing
end NavierStokes.Linear
