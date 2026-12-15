module

public import NavierStokes.Potential.HarmonicContinuation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Continuation of a constant harmonic distribution
-/

@[expose] public section

open Set MeasureTheory TopologicalSpace
open scoped Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {U : Opens (Point d)}

theorem integral_partialTest_zero (v : Point d) (φ : 𝓓(U, ℝ)) :
    (∫ x, partialTest v φ x) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ φ x v) := by
    rw [← partialTest_coe]
    exact (partialTest v φ).continuous.integrable_of_hasCompactSupport
      (partialTest v φ).hasCompactSupport
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := ⇑φ) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (fun _ _ => differentiableAt_const _) (fun x _ => φ.contDiff.differentiable (by simp) x)
  rw [partialTest_coe]
  simpa using he

def constantDistribution (U : Opens (Point d)) (c : ℝ) : 𝓓'(U, ℝ) :=
  Distribution.ofFun U (fun _ => c) volume ⊤

theorem constantDistribution_apply (c : ℝ) (φ : 𝓓(U, ℝ)) :
    constantDistribution U c φ = c * ∫ x, φ x := by
  have hi : LocallyIntegrableOn (fun _ : Point d => c) U volume := locallyIntegrableOn_const c
  rw [constantDistribution, Distribution.ofFun_apply hi]
  simp only [smul_eq_mul, integral_const_mul, mul_comm]

theorem harmonicContinuation_constant [NeZero d] (U : Opens (Point d))
    (hU : IsConnected (U : Set (Point d))) (T : 𝓓'(U, ℝ))
    (hΔ : ∀ φ : 𝓓(U, ℝ), T (∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)) = 0)
    (c : ℝ) (hB : ∃ B : Set (Point d), IsOpen B ∧ B.Nonempty ∧ B ⊆ U ∧
      ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → T φ = c * ∫ x, φ x) :
    ∀ φ : 𝓓(U, ℝ), T φ = c * ∫ x, φ x := by
  have he : T - constantDistribution U c = 0 := by
    apply harmonicContinuation U hU
    · intro φ
      change T (∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)) -
        constantDistribution U c (∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)) = 0
      rw [hΔ, map_sum]
      simp only [constantDistribution_apply, integral_partialTest_zero, mul_zero,
        Finset.sum_const_zero, sub_zero]
    · obtain ⟨B,ho,hn,hs,hb⟩ := hB
      refine ⟨B,ho,hn,hs,fun φ hφ => ?_⟩
      change T φ - constantDistribution U c φ = 0
      rw [constantDistribution_apply, hb φ hφ, sub_self]
  rw [sub_eq_zero.mp he]
  exact constantDistribution_apply c

end NavierStokes.Potential
