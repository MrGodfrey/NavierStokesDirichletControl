module

public import NavierStokes.Energy.MixedTestError
import Mathlib.Tactic.Ring

/-!
# The limit identity on an embedded space of tests

In the projected trilinear term, first subtract the projection error.
The remaining tests have zero trace and allow the flux representation.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Energy

variable {X H G Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {a b : ℝ}

theorem projected_skew_limit (M : X →L[ℝ] H) (K : X →L[ℝ] G) (L : Y →L[ℝ] X)
    (T : X →L[ℝ] X →L[ℝ] StrongDual ℝ X) {P : ℕ → X →L[ℝ] X}
    (hp : ∀ n z, ‖P n z‖ ≤ ‖z‖) (ht : ∀ z, Tendsto (fun n => P n z) atTop (𝓝 z))
    {u : ℕ → ℝ → X} {v : ℝ → X} (hu : WeakL2 (timeMeasure a b) atTop u v)
    {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 (timeMeasure a b) ≤ C)
    {F : ℕ → ℝ → StrongDual ℝ Y} {f : ℝ → StrongDual ℝ Y}
    (hF : ∀ n, MemLp (F n) 1 (timeMeasure a b)) (hf : MemLp f 1 (timeMeasure a b))
    (tF : Tendsto (fun n => lpNorm (fun t => F n t - f t) 1 (timeMeasure a b)) atTop (𝓝 0))
    (hflux : ∀ n t z, T (u n t) (u n t) (L z) = F n t z)
    {φ : ℝ → Y} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (he : ∀ n, (∫ t, ⟪M (L (deriv φ t)), M (u n t)⟫ +
      (-1 * ⟪K (L (φ t)), K (u n t)⟫ -
        T (u n t) (u n t) (P n (L (φ t)))) ∂timeMeasure a b) = 0) :
    (∫ t, -⟪M (L (deriv φ t)), M (v t)⟫ + ⟪K (L (φ t)), K (v t)⟫ +
      f t (φ t) ∂timeMeasure a b) = 0 := by
  have hm : MemLp φ 2 (timeMeasure a b) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (deriv φ) 2 (timeMeasure a b) :=
    (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  have hψ := L.continuous.comp hφ.continuous
  have hmass := (hd.continuousLinearMap_comp L).continuousLinearMap_comp M
  have hgrad := (hm.continuousLinearMap_comp L).continuousLinearMap_comp K
  obtain ⟨R,hR⟩ := hφ.continuous.bounded_above_of_compact_support hc
  let E := fun n t => T (u n t) (u n t) (L (φ t) - P n (L (φ t)))
  have hE (n : ℕ) : Integrable (E n) (timeMeasure a b) :=
    test_triple_integrable T (hu.mem n) (hψ.sub ((P n).continuous.comp hψ))
  have tE : Tendsto (fun n => ∫ t, E n t ∂timeMeasure a b) atTop
      (𝓝 (∫ _t, (0 : ℝ) ∂timeMeasure a b)) := by
    rw [integral_zero]
    exact test_projection_error T hu.mem hC hp ht hψ
  have tFφ := pairing_tendsto (z := φ) (w := fun _ => φ) hF hf tF
    (fun _ => hm.aestronglyMeasurable) (fun _ => Eventually.of_forall hR)
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hstage (n : ℕ) : (∫ t, ⟪M (L (deriv φ t)), M (u n t)⟫ +
      (-1 * ⟪K (L (φ t)), K (u n t)⟫ - F n t (φ t) + E n t) ∂timeMeasure a b) = 0 := by
    refine Eq.trans ?_ (he n)
    apply integral_congr_ae
    filter_upwards with t
    simp only [E,map_sub,hflux]
    ring
  have h := test_limit_algebra
    (fun n => path_inner_integrable hmass ((hu.map M).mem n))
    (fun n => path_inner_integrable hgrad ((hu.map K).mem n))
    (fun n => pairing_integrable (hF n) hm.aestronglyMeasurable (Eventually.of_forall hR)) hE
    (path_inner_integrable hmass (hu.map M).limit)
    (path_inner_integrable hgrad (hu.map K).limit)
    (pairing_integrable hf hm.aestronglyMeasurable (Eventually.of_forall hR))
    (integrable_const (0 : ℝ))
    ((hu.map M).test _ hmass) ((hu.map K).test _ hgrad) tFφ tE hstage
  simpa only [sub_zero] using h

end NavierStokes.Energy
