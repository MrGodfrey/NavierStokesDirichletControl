module

public import NavierStokes.Observability.HeatScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Lower-order terms in the scalar Carleman identity

The symbol M bounds four fixed spatial derivatives. We isolate the
terms which lose a power of λ relative to the positive mass term.
All numerical constants are independent of the interval length.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

/-- Remainder for g = |∇η|², k = Δη, p = ∇g·∇η and j = Δg.
The three time-dependent factors b, e and f are controlled by
`weighted_time_bounds`. -/
def remainder (L w g k p j b e f : ℝ) :=
    2*L^3*w^3*(g*k+p)
    + 4*L^2*w*b*g
    + 2*L*w*(L*g-k)*e
    - f
    - 2*L^2*w*((L^2*g + L*k)*g + 2*L*p + j)
    - 2*L^2*w^2*(L*g-k)^2

variable {L w M g k p j b e f : ℝ}

private theorem linear_combo (hL : 1 ≤ L) (hg : |g| ≤ M) (hk : |k| ≤ M) :
    |L*g-k| ≤ 2*L*M := by
  have hm := (abs_nonneg _).trans hg
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hL)]
  linarith only [mul_le_mul_of_nonneg_left hg (zero_le_one.trans hL),hk,
    le_mul_of_one_le_left hm hL]

private theorem adjusted_combo (hL : 1 ≤ L) (hM : 1 ≤ M) (hg : |g| ≤ M)
    (hk : |k| ≤ M) (hp : |p| ≤ M) (hj : |j| ≤ M) :
    |(L^2*g + L*k)*g + 2*L*p + j| ≤ 5 * L^2 * M^2 := by
  have hl := zero_le_one.trans hL
  have hm := zero_le_one.trans hM
  have h₁ : L*M ≤ L^2*M := mul_le_mul_of_nonneg_right (by nlinarith) hm
  have h₂ : L^2*M ≤ L^2*M^2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h₃ : |L^2*g + L*k| ≤ 2 * L^2 * M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hl]
    linarith only [h₁,mul_le_mul_of_nonneg_left hg (sq_nonneg L),mul_le_mul_of_nonneg_left hk hl]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*L by positivity)]
  linarith only [mul_le_mul h₃ hg (abs_nonneg g) (by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*L by positivity),hj,h₁,h₂,le_mul_of_one_le_left hm hL]

private theorem abs_sum (a b c x y z : ℝ) :
    |a + b + c - x - y - z| ≤ |a|+|b|+|c|+|x|+|y|+|z| := by
  linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_sub (a+b+c) x,
    abs_sub (a+b+c-x) y,abs_sub (a+b+c-x-y) z]

theorem remainder_le (hL : 1 ≤ L) (hw : L ≤ w) (hM : 1 ≤ M) (hg : |g| ≤ M)
    (hk : |k| ≤ M) (hp : |p| ≤ M) (hj : |j| ≤ M) (hb : |b| ≤ 4*w^2)
    (he : |e| ≤ 4*w^2) (hf : |f| ≤ 28*w^3) :
    |remainder L w g k p j b e f| ≤ 82 * L^3 * w^3 * M^2 := by
  have hl := zero_le_one.trans hL
  have hm := zero_le_one.trans hM
  have hw₀ := hl.trans hw
  have hgk : |g*k+p| ≤ 2*M^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hg hk (abs_nonneg k) hm]
  have h₁ := adjusted_combo hL hM hg hk hp hj
  have h₂ := linear_combo hL hg hk
  unfold remainder
  refine (abs_sum _ _ _ _ _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg hl,abs_of_nonneg hw₀,
    abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  calc
    _ ≤ 2*L^3*w^3*(2*M^2) + 4*L^2*w*(4*w^2)*M +
        2*L*w*(2*L*M)*(4*w^2) + 28*w^3 + 2*L^2*w*(5*L^2*M^2) +
        2*L^2*w^2*(2*L*M)^2 := by gcongr
    _ ≤ 82 * L^3 * w^3 * M^2 := by
      have h₃ : L^2 * w^3 * M ≤ L^3 * w^3 * M^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide))
          (by positivity)) (by nlinarith) hm (by positivity)
      have h₄ : w^3 ≤ L^3 * w^3 * M^2 :=
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM))
      have h₅ := mul_le_mul_of_nonneg_left
        (hw.trans (show w ≤ w^2 by nlinarith [hL.trans hw]))
        (show 0 ≤ L^3*w*M^2 by positivity)
      have h₆ := mul_le_mul_of_nonneg_left hw (show 0 ≤ L^3*w^2*M^2 by positivity)
      linarith only [h₃,h₄,h₅,h₆]

end NavierStokes.Observability.Heat
