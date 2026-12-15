module

public import NavierStokes.Observability.HeatPotential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform scalar bounds for the weighted heat coefficients

The small-time scale is handled before applying any spatial derivative
bounds. In particular X ≥ λ and both q′β and q′(exp(10λ)−β) are of
order X² uniformly for λ ≥ 8.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {l s t L b : ℝ}

theorem q₁_quadratic (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) :
    |q₁ s l t| ≤ 4 * (q s l t)^2 := by
  have hq := one_le_q hs ht
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,← pow_mul]
  exact (q₁_bound hs ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq (by decide)) (by positivity))

theorem q₂_cubic (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) :
    |q₂ s l t| ≤ 28 * (q s l t)^3 := by
  have hq := one_le_q hs ht
  have hp := zero_lt_one.trans_le hq
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
  rw [sq_abs,mul_pow,← pow_mul]
  exact (q₂_bound hs ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq (by decide)) (by positivity))

theorem numerator_bounds (hL : 8 ≤ L) (hb : b ∈ Icc 0 1) :
    0 ≤ numerator L b ∧ numerator L b ≤ β L b ^ 2 := by
  obtain ⟨h₁,h₂⟩ := β_bounds hL hb
  refine ⟨sub_nonneg.mpr (by linarith [exp_gap hL]),
    (sub_le_self _ (zero_le_one.trans h₁)).trans ?_⟩
  rw [β,sq,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg (by linarith : 0 ≤ L) hb.1]

theorem X_large (hL : 8 ≤ L) (hb : b ∈ Icc 0 1) (hs : l ^ 4 + l ^ 8 ≤ s)
    (ht : t ∈ Ioo 0 l) : L ≤ X L (q s l t) b := by
  have h : L ≤ β L b := by
    unfold β
    linarith [Real.add_one_le_exp (L*(8+b)),mul_nonneg (by linarith : 0 ≤ L) hb.1]
  exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_q hs ht))

theorem weighted_time_bounds (hL : 8 ≤ L) (hb : b ∈ Icc 0 1)
    (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) :
    let w := X L (q s l t) b
    |q₁ s l t * β L b| ≤ 4 * w ^ 2 ∧
    |q₁ s l t * numerator L b| ≤ 4 * w ^ 2 ∧
    |q₂ s l t * numerator L b| ≤ 28 * w ^ 3 := by
  have hβ := (β_bounds hL hb).1
  obtain ⟨hn,hp⟩ := numerator_bounds hL hb
  have hq := zero_lt_one.trans_le (one_le_q hs ht)
  have ht₁ := q₁_quadratic hs ht
  have ht₂ := q₂_cubic hs ht
  simp only [X,mul_pow,← mul_assoc,abs_mul,abs_of_nonneg hn,
    abs_of_nonneg (zero_le_one.trans hβ)]
  exact ⟨mul_le_mul ht₁ ((pow_one (β L b)).ge.trans (pow_le_pow_right₀ hβ (by decide)))
      (zero_le_one.trans hβ) (by positivity),
    mul_le_mul ht₁ hp hn (by positivity),
    mul_le_mul ht₂ (hp.trans (pow_le_pow_right₀ hβ (by decide))) hn (by positivity)⟩

end NavierStokes.Observability.Heat
