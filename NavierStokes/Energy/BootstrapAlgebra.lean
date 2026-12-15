module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise inequalities for the Stokes and modified-energy tests

The estimates use `ρ = δ²`, `ε²` or `δ`. The barrier is chosen before the
small scale, and the bound on the final interval is uniform in that scale.
-/

@[expose] public section

namespace NavierStokes.Energy

variable {ρ C A B D K : ℝ}

/-- Growth bound for the derivative of `ρ Y²` before reaching the barrier. -/
theorem scaled_square_growth {y z : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hK : 1 ≤ K) (hsmall : ρ * K ^ 2 ≤ 1) (hy : 0 ≤ y) (hyk : y ≤ K)
    (hz : z ≤ A * ((y + 1) / ρ + y ^ 3)) :
    ρ * (z * y + y * z) ≤ 6 * A * K * y := by
  have hcub : ρ * y ^ 3 ≤ K := by
    calc
      _ ≤ ρ * K ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyk 3) hρ.le
      _ = ρ * K ^ 2 * K := by ring
      _ ≤ 1 * K := mul_le_mul_of_nonneg_right hsmall (hy.trans hyk)
      _ = K := one_mul _
  have hz' : ρ * z ≤ A * (3 * K) := by
    calc
      _ ≤ ρ * (A * ((y + 1) / ρ + y ^ 3)) := mul_le_mul_of_nonneg_left hz hρ.le
      _ = A * (y + 1 + ρ * y ^ 3) := by
        rw [mul_left_comm ρ A, mul_add, mul_div_cancel₀ _ hρ.ne']
      _ ≤ A * (3 * K) := mul_le_mul_of_nonneg_left (by linarith only [hyk, hK, hcub]) hA
  linarith only [mul_le_mul_of_nonneg_right hz' hy]

/-- The integrating factor `w` cancels the linear growth. Keeping the term
`y / 2` gives a simultaneous estimate for the integrated gradient. -/
theorem weighted_growth {e z y w M : ℝ}
    (hc : 0 ≤ C) (hρ : 0 ≤ ρ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hy : 0 ≤ y) (hw : 1 ≤ w) (hwM : w ≤ M) (hz : z + y / 2 ≤ C * (e + e ^ 3 + ρ)) :
    w * (2 * C * (-1)) * e + w * z ≤ M * C * ρ - (1 / 2) * y := by
  have he3 : e ^ 3 ≤ e := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he he1 2) he]
  have hlin : z - 2 * C * e + y / 2 ≤ C * ρ := by
    linarith only [hz, mul_le_mul_of_nonneg_left he3 hc]
  have hm := (mul_le_mul_of_nonneg_left hlin (zero_le_one.trans hw)).trans
    (mul_le_mul_of_nonneg_right hwM (mul_nonneg hc hρ))
  linarith only [hm, mul_le_mul_of_nonneg_right hw hy]

/-- Growth of `(t - s) Y(t)` on a final interval of length `l`. -/
theorem terminal_growth {y z u l : ℝ} (hD : 0 ≤ D) (hy : 0 ≤ y) (hK : y ≤ K)
    (hu : 0 ≤ u) (hul : u ≤ l) (hz : z ≤ D * (y + y ^ 3)) :
    1 * y + u * z ≤ (1 + l * D * (1 + K ^ 2)) * y := by
  have hcub : y + y ^ 3 ≤ (1 + K ^ 2) * y := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hK 2) hy]
  have hb := hz.trans (mul_le_mul_of_nonneg_left hcub hD)
  have hv : 0 ≤ D * ((1 + K ^ 2) * y) :=
    mul_nonneg hD (mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) hy)
  have hw := (mul_le_mul_of_nonneg_left hb hu).trans (mul_le_mul_of_nonneg_right hul hv)
  linarith only [hw]

/-- Drop a nonnegative dissipation from a Stokes inequality. The residual
can be as large as `1 / ρ`, as happens in the second and third applications. -/
theorem stokes_growth {y z d r : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hr : ρ * r ≤ 1) (hz : z + d ≤ A * (y / ρ + y ^ 3 + r)) :
    z ≤ A * ((y + 1) / ρ + y ^ 3) := by
  have hr' : r ≤ 1 / ρ := (le_div_iff₀ hρ).mpr ((mul_comm _ _).trans_le hr)
  rw [add_div]
  exact (le_add_of_nonneg_right hd).trans
    (hz.trans (mul_le_mul_of_nonneg_left (by linarith only [hr']) hA))

/-- Choose `K` and a single positive threshold for the small parameter.
`B` bounds the modified energy divided by the scale, so `2 B` is the
corresponding constant for the integrated gradient. -/
theorem barrier_threshold (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ 6 * A * (2 * B) < K ∧
      ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → B * ρ < 1 ∧ ρ * K ^ 2 ≤ 1 := by
  let K := 1 + 6 * A * (2 * B)
  have hK : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) hA) (mul_nonneg (by norm_num) hB))
  have hL : 0 < B + K ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg hB (sq_nonneg K)) zero_lt_one
  refine ⟨K, hK, ?_, 1 / (B + K ^ 2 + 1), one_div_pos.mpr hL, ?_⟩
  · dsimp only [K]
    linarith
  · intro ρ hρ hr
    have h := (le_div_iff₀ hL).mp hr
    have hk := mul_nonneg hρ.le (sq_nonneg K)
    have hb := mul_nonneg hρ.le hB
    constructor <;> linarith only [h, hk, hb, hρ]

end NavierStokes.Energy
