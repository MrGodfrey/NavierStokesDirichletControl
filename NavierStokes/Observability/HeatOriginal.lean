module

public import NavierStokes.Observability.HeatCarleman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering derivatives of the original heat unknown

The same correction occurs in the formulas for the time derivative and
the Laplacian. This yields estimates for both, with a single bound on
the correction in terms of the conjugated mass and gradient.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {I : Set ℝ} {a y : ℝ → Point d → ℝ} {t : ℝ}

/-- Common correction in the two second-order expressions. -/
def correction (a y : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :=
  2 * dot (conjugate a y t) (a t) x +
    (lap (a t) x + dt a t x) * conjugate a y t x

theorem original_time (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    let u := conjugate a y
    Real.exp (-a t x) * dt y t x = minus (u t) (dt u t) (a t) x + correction a y t x := by
  dsimp only [minus,correction]
  rw [conjugate_time ha hy ht]
  ring

theorem original_lap (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    Real.exp (-a t x) * lap (y t) x =
      -plus (conjugate a y t) (potential a t) x + correction a y t x := by
  have h := conjugate_op ha hy ht x
  unfold op at h
  linarith only [h,original_time ha hy ht x]

theorem original_gradient (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    Real.exp (-a t x) • gradient (y t) x =
      gradient (conjugate a y t) x + conjugate a y t x • gradient (a t) x := by
  rw [conjugate_gradient ha hy ht,Pi.add_apply,neg_smul,add_assoc,neg_add_cancel,add_zero]

theorem original_second_bound (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I)
    (x : Point d) :
    let u := conjugate a y
    Real.exp (-2*a t x) * ((dt y t x)^2 + (lap (y t) x)^2) ≤
      2 * ((plus (u t) (potential a t) x)^2 + (minus (u t) (dt u t) (a t) x)^2) +
        4 * (correction a y t x)^2 := by
  dsimp only
  rw [show -2*a t x = -a t x + -a t x by ring,Real.exp_add,← sq,mul_add,← mul_pow,
    ← mul_pow,original_time ha hy ht,original_lap ha hy ht]
  nlinarith only [sq_nonneg (plus (conjugate a y t) (potential a t) x + correction a y t x),
    sq_nonneg (minus (conjugate a y t) (dt (conjugate a y) t) (a t) x - correction a y t x)]

theorem original_gradient_bound (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I)
    (x : Point d) :
    let u := conjugate a y
    Real.exp (-2*a t x) * ‖gradient (y t) x‖^2 ≤
      2 * ‖gradient (u t) x‖^2 + 2 * (u t x)^2 * dot (a t) (a t) x := by
  dsimp only
  rw [show -2*a t x = -a t x + -a t x by ring,Real.exp_add,← sq,← mul_pow,
    ← Real.norm_of_nonneg (Real.exp_pos _).le,← norm_smul,original_gradient ha hy ht,dot_self]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have hh := sq_nonneg (‖gradient (conjugate a y t) x‖ -
    |conjugate a y t x| * ‖gradient (a t) x‖)
  rw [norm_smul,Real.norm_eq_abs]
  nlinarith only [hh,show |conjugate a y t x|^2 * ‖gradient (a t) x‖^2 =
    (conjugate a y t x)^2 * ‖gradient (a t) x‖^2 by rw [sq_abs]]

private theorem sq_dot_le (u a : Point d → ℝ) (x : Point d) :
    dot u a x ^ 2 ≤ ‖gradient u x‖^2 * dot a a x := by
  rw [dot_self,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem correction_bound {M w L : ℝ} (a y : ℝ → Point d → ℝ) (t : ℝ)
    (x : Point d) (h₁ : dot (a t) (a t) x ≤ M * L^2 * w^2)
    (h₂ : |lap (a t) x + dt a t x| ≤ 6 * M * L^2 * w^2) :
    let u := conjugate a y
    correction a y t x ^ 2 ≤ 8 * M * L^2 * w^2 * ‖gradient (u t) x‖^2 +
      72 * M^2 * L^4 * w^4 * (u t x)^2 := by
  let u := conjugate a y
  have hD := (sq_dot_le (u t) (a t) x).trans
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  have hH := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) (sq_nonneg (u t x))
  rw [sq_abs] at hH
  have hh := sq_nonneg (2 * dot (u t) (a t) x - (lap (a t) x + dt a t x) * u t x)
  dsimp only [correction]
  unfold u at *
  linarith only [hD,hH,hh]

end NavierStokes.Observability.Heat
