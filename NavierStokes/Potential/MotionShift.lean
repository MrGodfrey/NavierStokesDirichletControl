module

public import NavierStokes.Potential.HarmonicShift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smoothness of translated space-time tests after a continuous linear map -/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric
open scoped ContDiff Distributions

noncomputable section

namespace NavierStokes.Potential

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens E} {K : Compacts E}
  {φ : 𝓓(U, ℝ)} {v : E} {I : Set ℝ}

theorem shift_line_derivative (L : 𝓓_{K}(E, ℝ) →L[ℝ] V) {t : ℝ}
    (h : ∀ᶠ z in 𝓝 (t • v), Fits K φ z) :
    HasDerivAt (fun s : ℝ => L (shift K φ (s • v)))
      (L (shift K (partialTest v φ) (t • v))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (L.continuous.continuousAt.tendsto.comp (shift_slope h v)).congr'
  exact Eventually.of_forall fun s => by simp only [Function.comp_apply,map_smul,map_sub,add_smul]

theorem shift_line_smooth (L : 𝓓_{K}(E, ℝ) →L[ℝ] V) (ho : IsOpen I)
    (h : ∀ t ∈ I, ∀ᶠ z in 𝓝 (t • v), Fits K φ z) :
    ContDiffOn ℝ ∞ (fun s : ℝ => L (shift K φ (s • v))) I := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing φ with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => (shift_line_derivative L (h t ht)).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨fun t ht => (shift_line_derivative L (h t ht)).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (ih (φ := partialTest v φ) (fun t ht => (h t ht).mono fun _ ha =>
      ha.partialTest v)).congr fun t ht => (shift_line_derivative L (h t ht)).deriv

theorem shift_compact {S : Set E} (hc : IsCompact S) (φ : 𝓓(U, ℝ)) :
    ∃ K : Compacts E, ∀ z ∈ S, Fits K φ z := by
  let K := (fun p : E × E => p.1 - p.2) '' (tsupport φ ×ˢ S)
  refine ⟨⟨K,(φ.hasCompactSupport.prod hc).image (continuous_fst.sub continuous_snd)⟩,?_⟩
  intro z hz y hy
  exact ⟨(y+z,z),⟨hy,hz⟩,add_sub_cancel_right y z⟩

theorem shift_line_compact [ProperSpace E] {a b : ℝ} (φ : 𝓓(U, ℝ)) (v : E) :
    ∃ K : Compacts E, ∀ t ∈ Ioo a b, ∀ᶠ z in 𝓝 (t • v), Fits K φ z := by
  obtain ⟨K,hK⟩ := shift_compact
    (((isCompact_Icc (a := a) (b := b)).prod (isCompact_closedBall (0:E) 1)).image
      ((continuous_fst.smul continuous_const).add continuous_snd) (f := fun p => p.1 • v + p.2)) φ
  refine ⟨K,fun t ht => ?_⟩
  filter_upwards [ball_mem_nhds (t • v) zero_lt_one] with z hz
  refine hK z ⟨(t,z - t • v),⟨Ioo_subset_Icc_self ht,?_⟩,add_sub_cancel _ _⟩
  simpa only [mem_closedBall,dist_zero_right,← dist_eq_norm] using
    (show dist z (t • v) ≤ 1 from (mem_ball.mp hz).le)

end NavierStokes.Potential
