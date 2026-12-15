module

public import NavierStokes.Linear.SmoothingProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The tensor product mollifier and its joint derivative bounds -/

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
variable {a b : ℝ}

def tensor (σ : ℝ) (f : Strong.Force (Lp E 2 μ) a b) (z : ℝ × X) : E :=
  avg σ (avg σ f z.1) z.2

theorem time_mem (a b : ℝ) : ∀ᵐ t ∂timeMeasure a b, t ∈ Icc a b :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht

theorem time_size {a b : ℝ} (hab : a ≤ b) (h : b-a ≤ 1) :
    Real.sqrt ((timeMeasure a b).real univ) ≤ 1 := by
  simp only [timeMeasure,measureReal_def,Measure.restrict_apply_univ]
  change Real.sqrt (volume.real (Ioo a b)) ≤ 1
  rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]
  exact Real.sqrt_le_one.mpr h

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem tensor_eq (hK : ∀ᵐ x ∂μ, x ∈ K) (σ : ℝ) (f : Strong.Force (Lp E 2 μ) a b) :
    tensor σ f = fun z : ℝ × X => evalMap E hK
      (profile K (ContinuousLinearMap.snd ℝ ℝ X) σ z) (avg σ f z.1) :=
  funext fun z => (evalMap_eq _ (projected (ContinuousLinearMap.snd ℝ ℝ X) σ) z hK).symm

omit [Nontrivial X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem tensor_smooth (hK : ∀ᵐ x ∂μ, x ∈ K) (σ : ℝ) (f : Strong.Force (Lp E 2 μ) a b) :
    ContDiff ℝ ∞ (tensor σ f) := by
  rw [tensor_eq hK]
  exact ((evalMap E hK).contDiff.comp (profile_smooth _ _)).clm_apply
    ((avg_smooth f (time_mem a b) σ).comp contDiff_fst)

theorem tensor_bound (hK : ∀ᵐ x ∂μ, x ∈ K) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a ≤ b → b-a ≤ 1 →
      ∀ (f : Strong.Force (Lp E 2 μ) a b) (σ : ℝ), 0 < σ → ∀ z,
      ‖iteratedFDeriv ℝ n (tensor σ f) z‖ ≤
        C * σ⁻¹ ^ (Module.finrank ℝ X + 1 + n) * ‖f‖ := by
  let A := ContinuousLinearMap.fst ℝ ℝ X
  let B := ContinuousLinearMap.snd ℝ ℝ X
  choose T hT ht using profile_bound A
  choose S hS hs using profile_bound B
  let c := fun j => (n.choose j : ℝ) * S j * T (n-j)
  have hc (j) : 0 ≤ c j := mul_nonneg (mul_nonneg (by positivity) (hS j)) (hT _)
  refine ⟨Real.sqrt (μ.real univ) * ∑ j ∈ Finset.range (n+1), c j,
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun j _ => hc j)),?_⟩
  intro a b hab hlen f σ hσ z
  let w := fun p => avg σ f (A p)
  have hw : ContDiff ℝ ∞ w := (avg_smooth f (time_mem a b) σ).comp A.contDiff
  have htw (j : ℕ) : ‖iteratedFDeriv ℝ j w z‖ ≤
      ‖f‖ * (T j * σ⁻¹ ^ (1+j)) := by
    refine (avg_profile_bound (time_mem a b) A f j σ z).trans ?_
    refine mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (time_size hab hlen))) ?_
      (norm_nonneg _) (norm_nonneg _)
    simpa only [Module.finrank_self] using ht j (Icc a b) σ hσ z
  rw [tensor_eq hK]
  refine ((evalMap E hK).norm_iteratedFDeriv_le_of_bilinear (profile_smooth B σ) hw z
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  rw [mul_assoc (Real.sqrt _),mul_assoc (Real.sqrt _)]
  refine mul_le_mul (evalMap_le _ _) ?_ (by positivity) (Real.sqrt_nonneg _)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hs j K σ hσ z) (by positivity)) (htw _)
    (norm_nonneg _) (by have := hS j; positivity)).trans_eq ?_
  rw [show Module.finrank ℝ X + 1 + n =
    (Module.finrank ℝ X + j) + (1 + (n-j)) by omega,pow_add]
  unfold c
  ring

end Smoothing
end NavierStokes.Linear
