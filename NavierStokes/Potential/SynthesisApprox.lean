module

public import NavierStokes.Spaces.Partition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-! # Finite sums of smooth scalar functions times vectors in a prescribed subspace -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Synthesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Submodule ℝ E} {I : Set ℝ} {f g : ℝ → E}

/-- Finite separated sums. Every scalar coefficient has support in I. -/
inductive Separated (M : Submodule ℝ E) (I : Set ℝ) : (ℝ → E) → Prop where
  | zero : Separated M I 0
  | term {α : ℝ → ℝ} {u : E} (hα : ContDiff ℝ ∞ α)
      (hs : tsupport α ⊆ I) (hu : u ∈ M) : Separated M I (fun t => α t • u)
  | add {f g : ℝ → E} (hf : Separated M I f) (hg : Separated M I g) : Separated M I (f+g)

theorem Separated.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (h : ∀ i, Separated M I (f i)) :
    Separated M I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Separated.smooth (h : Separated M I f) : ContDiff ℝ ∞ f := by
  induction h with
  | zero => exact contDiff_const
  | term hα _ _ => exact hα.smul contDiff_const
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Separated.cutoff (h : Separated M univ f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ I) :
    Separated M I (χ • f) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | @term α u hα _ hu =>
    have he : χ • (fun t => α t • u) = (fun t => (χ * α) t • u) := by
      funext t
      exact smul_smul (χ t) (α t) u
    rw [he]
    exact .term (hχ.mul hα) (tsupport_mul_subset_left.trans hs) hu
  | add _ _ h₁ h₂ => rw [smul_add]; exact h₁.add h₂

theorem uniform_approx (hI : IsCompact I) (hf : Continuous f)
    (hm : ∀ t, f t ∈ M.topologicalClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → E, Separated M univ g ∧ ∀ t ∈ I, dist (f t) (g t) ≤ ε := by
  let U := fun (u : M) => f ⁻¹' ball u.val ε
  have ho (u) : IsOpen (U u) := isOpen_ball.preimage hf
  have hc : I ⊆ ⋃ i, U i := by
    intro t _
    obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp
      (show f t ∈ closure (M : Set E) from hm t) ε hε
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,hd⟩
  obtain ⟨s,χ,V,_,hv,hχ,h1⟩ := finite_smooth_partition U ho hI hc
  refine ⟨∑ u ∈ s, fun t => χ u t • u.val,Separated.sum _ _ (fun u =>
    .term (hχ u).1 (subset_univ _) u.property),?_⟩
  intro t ht
  have he : f t - ∑ u ∈ s, χ u t • u.val = ∑ u ∈ s, χ u t • (f t - u.val) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,h1 t (hv ht),one_smul]
  rw [dist_eq_norm,Finset.sum_apply,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun u => χ u t * ε) ?_).trans ?_)
  · intro u _
    by_cases h : χ u t = 0
    · simp [h]
    have hm' : dist (f t) u.val < ε := (hχ u).2.2.1 (subset_tsupport _ h)
    have hn := ((hχ u).2.2.2 t).1
    rw [norm_smul,Real.norm_of_nonneg hn,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hm'.le hn
  · rw [← Finset.sum_mul,h1 t (hv ht),one_mul]

variable [CompleteSpace E]

theorem primitive_smooth (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ s in a..t, f s) ∧ deriv (fun t => ∫ s in a..t, f s) = f := by
  have hd (t) : HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a t)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have he := funext fun t => (hd t).deriv
  refine ⟨?_,he⟩
  suffices h : ContDiff ℝ (∞ + 1) (fun t => ∫ s in a..t, f s) by simpa using h
  rw [contDiff_succ_iff_deriv,he]
  exact ⟨fun t => (hd t).differentiableAt,by simp,hf⟩

theorem Separated.primitive (h : Separated M univ f) (a : ℝ) :
    Separated M univ (fun t => ∫ s in a..t, f s) := by
  induction h with
  | zero => simp; exact .zero
  | term hα _ hu =>
    simp_rw [intervalIntegral.integral_smul_const]
    exact .term (primitive_smooth hα a).1 (subset_univ _) hu
  | @add f g hf hg h₁ h₂ =>
    have he (t) := intervalIntegral.integral_add (μ := volume)
      (hf.smooth.continuous.intervalIntegrable a t) (hg.smooth.continuous.intervalIntegrable a t)
    simp_rw [Pi.add_apply,he]
    exact h₁.add h₂

end NavierStokes.Synthesis
