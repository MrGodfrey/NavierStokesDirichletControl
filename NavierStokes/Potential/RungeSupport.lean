module

public import NavierStokes.Potential.HarmonicConstant
import Mathlib.Tactic.FieldSimp

/-!
# Mean-zero sources and localization on open subsets
-/

@[expose] public section

open Set MeasureTheory TopologicalSpace
open scoped Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {U V : Opens (Point d)}

theorem constant_on_support_of_mean_zero (T : 𝓓'(U, ℝ)) {B : Set (Point d)}
    (h : ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → (∫ x, φ x) = 0 → T φ = 0) :
    ∃ c : ℝ, ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → T φ = c * ∫ x, φ x := by
  let I := constantDistribution U 1
  have hI (φ : 𝓓(U, ℝ)) : I φ = ∫ x, φ x := by simp [I, constantDistribution_apply]
  by_cases he : ∃ ψ : 𝓓(U, ℝ), tsupport ψ ⊆ B ∧ I ψ ≠ 0
  · obtain ⟨ψ,hψ,hn⟩ := he
    refine ⟨T ψ / I ψ, fun φ hφ => ?_⟩
    let a := I φ / I ψ
    have hs : tsupport (φ - a • ψ) ⊆ B := by
      refine (tsupport_sub φ (a • ψ)).trans (union_subset hφ ?_)
      exact (tsupport_smul_subset_right (fun _ => a) ψ).trans hψ
    have hz : I (φ - a • ψ) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
    have ht := h _ hs ((hI _).symm.trans hz)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ht
    rw [ht, ← hI φ]
    unfold a
    field_simp
  · refine ⟨0, fun φ hφ => ?_⟩
    rw [zero_mul]
    exact h _ hφ ((hI _).symm.trans (Classical.byContradiction fun hh => he ⟨φ,hφ,hh⟩))

theorem harmonicContinuation_mean_zero [NeZero d] (U : Opens (Point d))
    (hU : IsConnected (U : Set (Point d))) (T : 𝓓'(U, ℝ))
    (hΔ : ∀ φ : 𝓓(U, ℝ), T (∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)) = 0)
    (B : Set (Point d)) (ho : IsOpen B) (hn : B.Nonempty) (hs : B ⊆ U)
    (h : ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → (∫ x, φ x) = 0 → T φ = 0) :
    ∃ c : ℝ, ∀ φ : 𝓓(U, ℝ), T φ = c * ∫ x, φ x := by
  obtain ⟨c,hc⟩ := constant_on_support_of_mean_zero T h
  exact ⟨c, harmonicContinuation_constant U hU T hΔ c ⟨B, ho, hn, hs, hc⟩⟩

def includeTest (_h : V ≤ U) : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  TestFunction.monoCLM ℝ

theorem includeTest_coe (h : V ≤ U) (φ : 𝓓(V, ℝ)) : ⇑(includeTest h φ) = φ := by
  rw [includeTest, TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl,h⟩]

theorem includeTest_partial (h : V ≤ U) (v : Point d) (φ : 𝓓(V, ℝ)) :
    includeTest h (partialTest v φ) = partialTest v (includeTest h φ) := by
  ext x
  simp only [includeTest_coe, partialTest_coe]

def restrictDistribution (h : V ≤ U) (T : 𝓓'(U, ℝ)) : 𝓓'(V, ℝ) :=
  (includeTest h).precompCompactConvergenceCLM ℝ T

theorem restrictDistribution_apply (h : V ≤ U) (T : 𝓓'(U, ℝ)) (φ : 𝓓(V, ℝ)) :
    restrictDistribution h T φ = T (includeTest h φ) := rfl

end NavierStokes.Potential
