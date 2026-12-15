module

public import NavierStokes.Linear.SmoothingOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrable finite families of oscillatory terms -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


def Captured (a b : ℝ) (f : ℝ → ℝ) (R : ℝ) : Prop :=
  Integrable f (timeMeasure a b) ∧ |∫ t, f t ∂timeMeasure a b| ≤ R

variable {a b δ R S ν : ℝ} {f g : ℝ → ℝ} {k : ℕ}

namespace Captured

theorem congr (hf : Captured a b f R) (he : ∀ t ∈ Ioo a b, f t = g t) : Captured a b g R := by
  have h : f =ᵐ[timeMeasure a b] g := (ae_restrict_mem measurableSet_Ioo).mono he
  exact ⟨hf.1.congr h,(integral_congr_ae h) ▸ hf.2⟩

theorem mono (hf : Captured a b f R) (he : R ≤ S) : Captured a b f S :=
  ⟨hf.1,hf.2.trans he⟩

theorem add (hf : Captured a b f R) (hg : Captured a b g S) :
    Captured a b (fun t => f t + g t) (R + S) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1]
  exact (abs_add_le _ _).trans (add_le_add hf.2 hg.2)

theorem mul (hf : Captured a b f R) (c : ℝ) :
    Captured a b (fun t => c * f t) (|c| * R) := by
  refine ⟨hf.1.const_mul c,?_⟩
  rw [integral_const_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ s, Captured a b (F i) (C i)) :
    Captured a b (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, C i) := by
  have hi := fun i hi => (h i hi).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2)

theorem cos (hab : a ≤ b) (hl : b-a ≤ 1) (hν : 1 ≤ |ν| * δ^2) (hR : 0 ≤ R)
    (θ : ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo a b)
    (hb : ∀ t ∈ Ioo a b, |iteratedDeriv k f t| ≤ R) :
    Captured a b (fun t => f t * Real.cos (ν*t+θ)) (δ^(2*k) * R) := by
  have hi : Continuous (fun t => f t * Real.cos (ν*t+θ)) :=
    hf.continuous.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  exact ⟨hi.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self,osc_scale hab hl hν hR k θ hf hs hb⟩

theorem speed (hab : a ≤ b) (hl : b-a ≤ 1) (hν : 1 ≤ |ν| * δ^2) (hR : 0 ≤ R)
    (θ : ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo a b)
    (hb : ∀ t ∈ Ioo a b, |iteratedDeriv (k+1) f t| ≤ R) :
    Captured a b (fun t => ν * (f t * Real.cos (ν*t+θ))) (δ^(2*k) * R) := by
  refine ⟨((cos hab hl hν hR θ hf hs hb).1.const_mul ν),?_⟩
  have he := osc_scale hab hl hν hR k (θ-Real.pi/2) (ContDiff.deriv' (hf.of_le (by simp)))
    (tsupport_deriv_subset.trans hs) (by rwa [iteratedDeriv_succ'] at hb)
  rw [timeMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul,osc_ibp hab hf hs,abs_neg]
  rwa [timeMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab] at he

theorem product {μ : ℝ} (hab : a ≤ b) (hl : b-a ≤ 1)
    (hp : 1 ≤ |ν+μ| * δ^2) (hm : ν ≠ μ → 1 ≤ |ν-μ| * δ^2) (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo a b)
    (hb : ∀ t ∈ Ioo a b, |iteratedDeriv k f t| ≤ R) :
    Captured a b (fun t => f t * (Real.cos (ν*t) * Real.cos (μ*t) - if ν = μ then 1/2 else 0))
      (δ^(2*k) * R) := by
  have h₁ := cos hab hl hp hR 0 hf hs hb
  by_cases he : ν = μ
  · have hn : 0 ≤ δ^(2*k) * R := by rw [pow_mul]; positivity
    refine ((h₁.mul (1/2)).mono (mul_le_of_le_one_left hn (by norm_num))).congr ?_
    intro t _
    rw [ite_eq_left he,add_zero,add_mul,Real.cos_add,he]
    linear_combination -(f t/2) * Real.sin_sq_add_cos_sq (μ*t)
  have h₂ := cos hab hl (hm he) hR 0 hf hs hb
  refine (((h₁.add h₂).mul (1/2)).mono (by rw [abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]; linarith)).congr ?_
  intro t _
  rw [ite_eq_right he,add_zero,add_zero,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
  ring

end Captured
end Smoothing
end NavierStokes.Linear
