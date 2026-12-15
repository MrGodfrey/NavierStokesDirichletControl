module

public import NavierStokes.Linear.WeightedAlgebra
public import NavierStokes.Observability.Weights
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on the derivatives of the time weights

Retaining the full factor κ in the estimate on the fourth power of the
logarithmic rate yields an arbitrarily small coefficient after two
applications of the form estimate.
-/

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace NavierStokes.Linear.Weighted

open Observability

def alpha (L : ℝ) := 2 * (Real.exp (10*L) - β L 0)
def threshold (K L δ : ℝ) := max 272 ((K+|alpha L|+7)^4*4^4/δ^2)
def radius (κ l : ℝ) := q (scale κ l) l
def speed (κ l t : ℝ) := 4 * radius κ l t * (l / (t*(l-t)))
def cut (a t : ℝ) := 1 - a / t

variable {K L δ κ l a t : ℝ}

theorem threshold_lower (K L δ : ℝ) : 272 ≤ threshold K L δ := le_max_left _ _
theorem one_of_threshold (hκ : threshold K L δ ≤ κ) : 1 ≤ κ :=
  le_trans (by norm_num : (1:ℝ) ≤ 272) ((threshold_lower _ _ _).trans hκ)

theorem radius_lower (hκ : 1 ≤ κ) (ht : t ∈ Ioo 0 l) : 1 ≤ radius κ l t :=
  one_le_q (scale_lower hκ l) ht

theorem speed_lower (hκ : 1 ≤ κ) (hl : l ≤ 1) (ht : t ∈ Ioo 0 l) :
    1 ≤ speed κ l t := by
  have hp := prod_pos ht
  have h := ht.1.trans ht.2
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (radius_lower hκ ht))
    ((one_le_div hp).mpr ((prod_le ht).trans (by nlinarith)))

theorem speed_pow (hκ : 1 ≤ κ) (_ht : t ∈ Ioo 0 l) :
    κ * speed κ l t ^ 4 ≤ 4 ^ 4 * radius κ l t ^ 5 := by
  have hk := zero_lt_one.trans_le hκ
  have hr : κ * (l / (t*(l-t)))^4 ≤ radius κ l t := by
    rw [div_pow,← mul_div_assoc,radius,q]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold scale
    rw [mul_add]
    exact le_add_of_nonneg_right (by positivity)
  unfold speed
  calc
    _ = 4^4 * radius κ l t ^ 4 * (κ * (l / (t*(l-t)))^4) := by ring
    _ ≤ 4^4 * radius κ l t ^ 4 * radius κ l t := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

theorem speed_sq (hδ : 0 < δ) (hκ : threshold K L δ ≤ κ) (ht : t ∈ Ioo 0 l) :
    ((K+|alpha L|+7)*speed κ l t)^2 ≤ δ * (radius κ l t ^ 2 * Real.sqrt (radius κ l t)) := by
  have hk := one_of_threshold hκ
  have hr := zero_lt_one.trans_le (radius_lower hk ht)
  have h : (K+|alpha L|+7)^4*4^4 ≤ κ * δ^2 :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hκ)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_pow,mul_pow δ,mul_pow,Real.sq_sqrt hr.le]
  have hh := mul_le_mul_of_nonneg_left (speed_pow hk ht)
    (show 0 ≤ (K+|alpha L|+7)^4 by positivity)
  have hp : 0 < κ := zero_lt_one.trans_le hk
  apply le_of_mul_le_mul_left _ hp
  norm_num
  calc
    _ = (K+|alpha L|+7)^4 * (κ * speed κ l t ^ 4) := by ring
    _ ≤ _ := hh
    _ = (K+|alpha L|+7)^4*4^4 * radius κ l t ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hr.le 5)
    _ = _ := by ring

theorem radius_deriv_bound (hκ : 1 ≤ κ) (ht : t ∈ Ioo 0 l) :
    |q₁ (scale κ l) l t| ≤ speed κ l t := by
  have hr := zero_lt_one.trans_le (radius_lower hκ ht)
  have ha : |l-2*t| ≤ l := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  change |(-4 * radius κ l t * (l-2*t)) / (t*(l-t))| ≤ _
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (prod_pos ht),abs_of_pos hr,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 4),speed,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (prod_pos ht).le

theorem cut_mem (ha : 0 < a) (hat : a ≤ t) : cut a t ∈ Icc 0 1 := by
  have ht := ha.trans_le hat
  exact ⟨sub_nonneg.mpr ((div_le_one ht).mpr hat),sub_le_self _ (by positivity)⟩

theorem cut_lower (ha : 0 < a) (hat : 2*a ≤ t) : 1/2 ≤ cut a t := by
  have ht : 0 < t := by linarith
  unfold cut
  have h : a/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  linarith

theorem cut_deriv (ht : 0 < t) : HasDerivAt (cut a) (a / t^2) t := by
  convert! (((hasDerivAt_const t a).fun_div (hasDerivAt_id' t) ht.ne').const_sub 1) using 1
  ring

theorem cut_deriv_bound (hκ : 1 ≤ κ) (ht : t ∈ Ioo 0 l) (ha : 0 < a) (hat : a ≤ t) :
    |a/t^2| ≤ speed κ l t := by
  have ht0 := ht.1
  have hlt := sub_pos.mpr ht.2
  rw [abs_of_pos (by positivity : 0 < a/t^2)]
  calc
    _ ≤ t/t^2 := div_le_div_of_nonneg_right hat (sq_nonneg _)
    _ = (l-t)/(t*(l-t)) := by field_simp
    _ ≤ l/(t*(l-t)) := div_le_div_of_nonneg_right (sub_le_self _ ht.1.le) (prod_pos ht).le
    _ ≤ _ := le_mul_of_one_le_left (by have := ht.1.trans ht.2; positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (radius_lower hκ ht))

end NavierStokes.Linear.Weighted
