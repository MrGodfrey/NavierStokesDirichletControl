module

public import NavierStokes.Energy.NormalInterpolation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-modulus estimate for the skew form

For a fixed mass bound the worst product of the L⁴ and graph norms
grows at most as the graph norm to the power 7/4.
-/

@[expose] public section

namespace NavierStokes.Energy.Galerkin

theorem quarter_skew_bound {d A S M ε : ℝ} (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r m x z y L B : ℝ),
      0 ≤ r → 0 ≤ m → m ≤ M → 0 ≤ x → x ≤ A * r → x ^ 4 ≤ m * (S * r) ^ 3 →
      z ≤ 1 → y ≤ A → |L| ≤ r → |B| ≤ d * x * (r * y + z * x) →
      |-1 * L - B| ≤ K + ε * r ^ 2 := by
  let c := S ^ (3/4 : ℝ) * M ^ (1/4 : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨K, hK, hk⟩ := sublinear_power (θ := 7/8) (by norm_num) (by norm_num)
    (by positivity : 0 ≤ 2 * d * A * c) (half_pos hε)
  refine ⟨1 ^ 2 / (4 * (ε/2)) + K, by positivity,
    fun r m x z y L B hr hm hm' hx hx' h4 hz hy hL hB => ?_⟩
  have hj : x ≤ c * r ^ (3/4 : ℝ) :=
    fourth_power_bound hM hS hr (h4.trans (mul_le_mul_of_nonneg_right hm' (by positivity)))
  have hw : r * y + z * x ≤ r * A + A * r := by
    exact add_le_add (mul_le_mul_of_nonneg_left hy hr)
      ((mul_le_of_le_one_left hx hz).trans hx')
  have hb : |B| ≤ K + ε / 2 * r ^ 2 := by
    refine ((hB.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hd hx))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hd) (by positivity))).trans ?_
    rw [show d * (c * r ^ (3/4 : ℝ)) * (r * A + A * r) =
        2 * d * A * c * (r ^ 2) ^ (7/8 : ℝ) by
      rw [← Real.rpow_natCast_mul hr, show (↑(2:ℕ) : ℝ) * (7/8) = 3/4 + 1 by norm_num,
        Real.rpow_add_of_nonneg hr (by norm_num) (by norm_num), Real.rpow_one]
      ring]
    exact hk _ (sq_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_one, one_mul]
  linarith only [hL, hb, linear_absorb (half_pos hε) 1 r]

end NavierStokes.Energy.Galerkin
