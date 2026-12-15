module

public import NavierStokes.Spaces.Domain
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carleman time scale and its first two derivatives

All bounds keep the time dependence explicit. The scaled coefficient s
is chosen once as κ (l⁴ + l⁸) and the time factor q includes s.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Observability

/-- Admissible scaling for the large parameter s on an interval of length l. -/
def scale (κ l : ℝ) := κ * (l ^ 4 + l ^ 8)

/-- The singular time factor is used in the open interval only. -/
def q (s l t : ℝ) := s / (t * (l-t)) ^ 4

variable {κ l t s : ℝ}

theorem prod_pos (ht : t ∈ Ioo 0 l) : 0 < t * (l-t) :=
  mul_pos ht.1 (sub_pos.mpr ht.2)

theorem prod_le (_ht : t ∈ Ioo 0 l) : t * (l-t) ≤ l ^ 2 :=
  by nlinarith [sq_nonneg (l - 2*t)]

theorem scale_lower (hκ : 1 ≤ κ) (l : ℝ) : l ^ 4 + l ^ 8 ≤ scale κ l :=
  le_mul_of_one_le_left (by positivity) hκ

theorem scale_upper (hκ : 1 ≤ κ) (hl : l ∈ Ioc 0 1) : scale κ l ≤ 2 * κ * l ^ 4 := by
  have h : l ^ 8 ≤ l ^ 4 := pow_le_pow_of_le_one hl.1.le hl.2 (by decide)
  unfold scale
  nlinarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans hκ)]

theorem one_le_q (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) : 1 ≤ q s l t := by
  apply (one_le_div (pow_pos (prod_pos ht) 4)).mpr
  calc
    _ ≤ (l^2)^4 := pow_le_pow_left₀ (prod_pos ht).le (prod_le ht) 4
    _ = l^8 := by ring
    _ ≤ s := (le_add_of_nonneg_left (by positivity : 0 ≤ l ^ 4)).trans hs

theorem q_middle (hκ : 1 ≤ κ) (hl : l ∈ Ioc 0 1) (ht : t ∈ Icc (l/3) (2*l/3)) :
    q (scale κ l) l t ≤ (2 * κ * 9 ^ 4) * (l ^ 4)⁻¹ := by
  have hp := hl.1
  have hm : l ^ 2 / 9 ≤ t * (l - t) :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  have hh : 0 < l ^ 2 / 9 := by positivity
  calc
    _ ≤ (2 * κ * l ^ 4) / (l ^ 2 / 9) ^ 4 :=
      div_le_div₀ (by have := zero_lt_one.trans_le hκ; positivity) (scale_upper hκ hl)
        (by positivity) (pow_le_pow_left₀ hh.le hm 4)
    _ = _ := by field_simp

/-- The first derivative of the singular weight. -/
def q₁ (s l t : ℝ) := -4 * q s l t * (l-2*t) / (t * (l-t))

/-- The second derivative of the singular weight. -/
def q₂ (s l t : ℝ) :=
  4 * q s l t * (5 * (l-2*t)^2 + 2 * (t * (l-t))) / (t * (l-t))^2

private theorem prod_deriv (l t : ℝ) :
    HasDerivAt (fun t => t * (l-t)) (l - 2*t) t := by
  convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub l) using 1
  ring

theorem q_deriv (s : ℝ) (ht : t ∈ Ioo 0 l) : HasDerivAt (q s l) (q₁ s l t) t := by
  have h := prod_pos ht
  have hh := (hasDerivAt_const t s).div ((prod_deriv l t).pow 4) (pow_ne_zero _ h.ne')
  convert hh using 1
  · rfl
  simp only [q₁,q,Pi.pow_apply]
  norm_num
  field_simp

theorem q₁_deriv (s : ℝ) (ht : t ∈ Ioo 0 l) : HasDerivAt (q₁ s l) (q₂ s l t) t := by
  have h := prod_pos ht
  have hh := (((q_deriv s ht).const_mul (-4)).mul
    (((hasDerivAt_id' t).const_mul 2).const_sub l)).div (prod_deriv l t) h.ne'
  convert hh using 1
  · rfl
  simp only [q₂,q₁,Pi.mul_apply]
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  field_simp
  ring

private theorem ratio_le (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) :
    (l / (t * (l-t))) ^ 4 ≤ q s l t := by
  rw [div_pow]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hs)
    (pow_nonneg (prod_pos ht).le 4)

theorem q₁_bound (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) :
    |q₁ s l t| ^ 4 ≤ 4 ^ 4 * q s l t ^ 5 := by
  have hq := zero_lt_one.trans_le (one_le_q hs ht)
  have hp := prod_pos ht
  have h : |l-2*t| ≤ l := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  calc
    _ ≤ (4 * q s l t * (l / (t * (l-t)))) ^ 4 := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [q₁,abs_div,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_neg,
        abs_of_pos (by norm_num : (0:ℝ) < 4),← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hp.le
    _ ≤ (4 * q s l t) ^ 4 * q s l t := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (ratio_le hs ht) (by positivity)
    _ = _ := by ring

theorem q₂_bound (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) :
    q₂ s l t ^ 2 ≤ 28 ^ 2 * q s l t ^ 3 := by
  have hq := zero_lt_one.trans_le (one_le_q hs ht)
  have hp := prod_pos ht
  have hb : 5 * (l-2*t)^2 + 2 * (t*(l-t)) ≤ 7 * l^2 := by nlinarith
  calc
    _ ≤ (28 * q s l t * (l / (t * (l-t)))^2) ^ 2 := by
      apply pow_le_pow_left₀ (by unfold q₂; positivity)
      rw [q₂,div_pow,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hb hq.le]
    _ ≤ (28 * q s l t)^2 * q s l t := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_left (ratio_le hs ht) (by positivity)
    _ = _ := by ring

end NavierStokes.Observability
