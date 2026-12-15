module

public import NavierStokes.Energy.GraphTestLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the projection from a skew test in the limit

Projections converge uniformly along a continuous test on a compact time
interval. The error therefore vanishes against uniformly L²-bounded graph paths,
without integrating by parts on the open boundary patch.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Energy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ}

variable {P : ℕ → X →L[ℝ] X} {φ : ℝ → X}

theorem test_projection_uniform (hp : ∀ n z, ‖P n z‖ ≤ ‖z‖)
    (ht : ∀ z, Tendsto (fun n => P n z) atTop (𝓝 z))
    (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ‖φ t - P n (φ t)‖ ≤ ε := by
  have hr : 0 < ε / 3 := by positivity
  obtain ⟨S,_,hs,hc⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_Icc (a := a) (b := b)).image hφ).totallyBounded _ hr
  have hs' : ∀ᶠ n in atTop, ∀ x ∈ S, dist (P n x) x < ε / 3 :=
    hs.eventually_all.mpr (fun x _ => Metric.tendsto_nhds.mp (ht x) _ hr)
  filter_upwards [hs'] with n hn
  intro t hm
  obtain ⟨x,hx,htx⟩ := Set.mem_iUnion₂.mp (hc ⟨t,hm,rfl⟩)
  have hx' : dist (φ t) x < ε / 3 := Metric.mem_ball.mp htx
  have he : dist (P n (φ t)) (P n x) ≤ dist (φ t) x := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact hp n _
  rw [← dist_eq_norm,dist_comm]
  exact (dist_triangle4 _ (P n x) x _).trans (by
    rw [dist_comm x (φ t)]
    linarith only [he,hx',hn x hx])

variable (T : X →L[ℝ] X →L[ℝ] StrongDual ℝ X)

private theorem test_triple_norm {M : ℝ} (hM : 0 < M)
    (h : ∀ x y, ‖T x y‖ ≤ M * ‖x‖ * ‖y‖) {x z : X} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖T x x z‖ ≤ r * M * ‖x‖ ^ 2 := by
  refine ((T x x).le_opNorm z).trans ?_
  refine (mul_le_mul (h x x) hz (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem test_triple_integrable {u : ℝ → X} (hu : MemLp u 2 (timeMeasure a b))
    (hφ : Continuous φ) : Integrable (fun t => T (u t) (u t) (φ t)) (timeMeasure a b) := by
  obtain ⟨M,hM,h⟩ := T.isBoundedBilinearMap.bound
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  have hc : Continuous (fun p : X × X => T p.1 p.1 p.2) :=
    ((T.continuous.comp continuous_fst).clm_apply continuous_fst).clm_apply continuous_snd
  refine (hu.norm.integrable_sq.const_mul (R * M)).mono'
    (hc.comp_aestronglyMeasurable (f := fun t => (u t,φ t))
      (hu.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact test_triple_norm T hM h (hR t (Ioo_subset_Icc_self ht))

theorem test_projection_error {u : ℕ → ℝ → X} (hu : ∀ n, MemLp (u n) 2 (timeMeasure a b))
    {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 (timeMeasure a b) ≤ C)
    (hp : ∀ n z, ‖P n z‖ ≤ ‖z‖) (ht : ∀ z, Tendsto (fun n => P n z) atTop (𝓝 z))
    (hφ : Continuous φ) :
    Tendsto (fun n => ∫ t, T (u n t) (u n t) (φ t - P n (φ t))
      ∂timeMeasure a b) atTop (𝓝 0) := by
  have hi (n : ℕ) : (∫ t, ‖u n t‖ ^ 2 ∂timeMeasure a b) ≤ C ^ 2 := by
    have h := pow_le_pow_left₀ lpNorm_nonneg (hC n) 2
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      (hu n).aestronglyMeasurable] at h
    norm_num at h
    rwa [← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M,hM,h⟩ := T.isBoundedBilinearMap.bound
  let r := ε / (M * C ^ 2 + 1)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [test_projection_uniform (a := a) (b := b) hp ht hφ hr] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((hu n).norm.integrable_sq.const_mul (r * M)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    exact test_triple_norm T hM h (hn t (Ioo_subset_Icc_self ht'))
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hi n) (by positivity)).trans_lt ?_
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hr).trans_eq
      (div_mul_cancel₀ _ (by positivity))

end NavierStokes.Energy
