module

public import NavierStokes.Spaces.ExtensionLine
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.Positivity

/-!
# A global first-order L¹ Sobolev estimate with unrestricted trace
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : Set (Point d)} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff_sobolev_one (hU : D.GridPatch U)
    {χ : Point d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) (hr : ∀ x, χ x ∈ Icc 0 1) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0}, NNReal.HolderConjugate d p →
      ∀ u : Point d → E, ContDiff ℝ 1 u →
        eLpNorm (χ • u) p D.bulk ≤ C *
          (eLpNorm u 1 D.bulk + eLpNorm (fderiv ℝ u) 1 D.bulk) := by
  obtain ⟨M,hM⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  let C := 1 + M.toNNReal
  refine ⟨C,?_⟩
  intro p hp u hu
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hs' : tsupport (χ • u) ⊆ U := by
    apply Subset.trans _ hs
    apply closure_mono
    intro x hx h
    exact hx (by rw [Pi.smul_apply',show χ x = 0 from h,zero_smul])
  refine (hU.sobolev_one (hχ'.smul hu) hc.smul_right hs' hp).trans ?_
  let a := fun x => ‖u x‖
  let b := fun x => ‖fderiv ℝ u x‖
  have he : eLpNorm (fderiv ℝ (χ • u)) 1 D.bulk ≤ C • eLpNorm (a + b) 1 D.bulk := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((hχ'.smul hu).continuous_fderiv one_ne_zero).aestronglyMeasurable
    filter_upwards with x
    rw [← NNReal.coe_le_coe,NNReal.coe_mul,coe_nnNorm,coe_nnNorm,Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      fderiv_smul (hχ'.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,
      Real.norm_of_nonneg (hr x).1,mul_add,add_comm]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right ((hM x).trans
        (le_trans (Real.le_coe_toNNReal M) (by simp [C]))) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right ((hr x).2.trans (by simp [C])) (norm_nonneg _)
  rw [ENNReal.smul_def,smul_eq_mul] at he
  refine he.trans (mul_le_mul_right ((eLpNorm_add_le le_rfl).trans_eq ?_) _)
  unfold a b
  rw [eLpNorm_norm _ hu.continuous.aestronglyMeasurable,
    eLpNorm_norm _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable]

theorem sobolev_one_unrestricted [NeZero d] (D : Domain d)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0}, NNReal.HolderConjugate d p →
      ∀ u : Point d → E, ContDiff ℝ 1 u →
        eLpNorm u p D.bulk ≤ C *
          (eLpNorm u 1 D.bulk + eLpNorm (fderiv ℝ u) 1 D.bulk) := by
  choose U ho hx hU using fun x : closure D.carrier => gridPatch_exists x.property
  have hcov : closure D.carrier ⊆ ⋃ x, U x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,χ,V,_,hKV,hχ,hs⟩ := finite_smooth_partition U ho D.compact_closure hcov
  choose C hC using fun i => cutoff_sobolev_one (E := E) (hU i) (hχ i).1
    (hχ i).2.1 (hχ i).2.2.1 (hχ i).2.2.2
  refine ⟨∑ i ∈ s, C i,?_⟩
  intro p hp u hu
  have he : u =ᵐ[D.bulk] ∑ i ∈ s, χ i • u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply',← Finset.sum_smul,hs x (hKV (subset_closure hx)),one_smul]
  rw [eLpNorm_congr_ae he,ENNReal.ofNNReal_finsetSum,Finset.sum_mul]
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp.symm.lt.le
  refine (eLpNorm_sum_le hp').trans (Finset.sum_le_sum fun i _ => ?_)
  exact hC i hp u hu

end NavierStokes.Domain
