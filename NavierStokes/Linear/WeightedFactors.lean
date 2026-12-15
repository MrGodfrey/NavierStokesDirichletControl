module

public import NavierStokes.Linear.WeightedSpeed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two cutoffs for successive time derivatives

The order of vanishing at the interior starting time doubles in
the second estimate. This leaves the entire first cutoff available
after the logarithmic derivative is squared.
-/

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace NavierStokes.Linear.Weighted

open Observability

variable {K L δ κ l a t : ℝ}

private theorem split_factor {X p p' b R n h : ℝ} (hK : 1 ≤ K)
    (hh : 1 ≤ h) (hX : 0 ≤ X) (hp : p ∈ Icc 0 1)
    (hn : |n| ≤ 4) (hd : |p'| ≤ h) (hb : |b| ≤ (|alpha L|+2)*h)
    (hr : X * ((K+|alpha L|+7)*h)^2 ≤ R) :
    Factor K (X*p^2) (X*(n*p*p'+b*p^2)) R := by
  have hk := zero_le_one.trans hK
  have hp0 := hp.1
  have hh0 := zero_le_one.trans hh
  have hR := (show 0 ≤ X * ((K+|alpha L|+7)*h)^2 by positivity).trans hr
  refine ⟨by positivity,hR,?_⟩
  have h1 : |n*p'+b*p| ≤ 4*h + (|alpha L|+2)*h := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hn hd (abs_nonneg _) (by norm_num)
    · rw [abs_mul,abs_of_nonneg hp0]
      exact (mul_le_of_le_one_right (abs_nonneg b) hp.2).trans hb
  have h2 : |X*(n*p*p'+b*p^2)| + (K+1)*(X*p^2) ≤ X*p*((K+|alpha L|+7)*h) := by
    rw [show X*(n*p*p'+b*p^2) = X*p*(n*p'+b*p) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ X*p)]
    calc
      _ = X*p*(|n*p'+b*p|+(K+1)*p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [h1,mul_le_mul_of_nonneg_left (hp.2.trans hh) (show 0 ≤ K+1 by positivity)]) (by positivity)
  calc
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 2
    _ = X*p^2 * (X*((K+|alpha L|+7)*h)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

def theta (κ L l t : ℝ) := Real.exp (-2 * A L (radius κ l t) 0)
def first (a κ L l t : ℝ) := theta κ L l t * Real.sqrt (radius κ l t) * cut a t ^ 2
def second (a κ L l t : ℝ) := theta κ L l t / radius κ l t ^ 2 * cut a t ^ 4

theorem theta_pos (κ L l t : ℝ) : 0 < theta κ L l t := Real.exp_pos _

theorem theta_deriv (κ L : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (theta κ L l) (theta κ L l t * (-alpha L * q₁ (scale κ l) l t)) t := by
  convert! (((q_deriv (scale κ l) ht).mul_const (Real.exp (10*L)-β L 0)).const_mul (-2)).exp
    using 1
  unfold theta A alpha radius
  ring

private theorem sqrt_deriv {r : ℝ → ℝ} {r' : ℝ} (hd : HasDerivAt r r' t) (hr : 0 < r t) :
    HasDerivAt (fun s => Real.sqrt (r s)) (Real.sqrt (r t) * (1/(2*r t) * r')) t := by
  have hs := Real.sqrt_pos.mpr hr
  convert! hd.sqrt hr.ne' using 1
  field_simp
  rw [Real.sq_sqrt hr.le]

private theorem base_deriv (hκ : 1 ≤ κ) (L : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (fun s => theta κ L l s * Real.sqrt (radius κ l s))
      (theta κ L l t * Real.sqrt (radius κ l t) *
        (q₁ (scale κ l) l t * (1/(2*radius κ l t)-alpha L))) t := by
  have hr := zero_lt_one.trans_le (radius_lower hκ ht)
  have hd : HasDerivAt (radius κ l) (q₁ (scale κ l) l t) t := q_deriv _ ht
  convert! (theta_deriv κ L ht).mul (sqrt_deriv hd hr) using 1
  ring

private theorem next_deriv (hκ : 1 ≤ κ) (L : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (fun s => theta κ L l s / radius κ l s ^ 2)
      (theta κ L l t / radius κ l t ^ 2 *
        (q₁ (scale κ l) l t * ((-2)/radius κ l t-alpha L))) t := by
  have hr := zero_lt_one.trans_le (radius_lower hκ ht)
  have hd : HasDerivAt (radius κ l) (q₁ (scale κ l) l t) t := q_deriv _ ht
  convert! (theta_deriv κ L ht).fun_div (hd.fun_pow 2) (pow_ne_zero _ hr.ne') using 1
  field_simp
  ring

theorem first_deriv (hκ : 1 ≤ κ) (a L : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (first a κ L l)
      (theta κ L l t * Real.sqrt (radius κ l t) *
        (2*cut a t*(a/t^2) + (q₁ (scale κ l) l t *
          (1/(2*radius κ l t)-alpha L))*cut a t^2)) t := by
  convert! (base_deriv hκ L ht).mul ((cut_deriv (a := a) ht.1).fun_pow 2) using 1
  ring

theorem second_deriv (hκ : 1 ≤ κ) (a L : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (second a κ L l)
      (theta κ L l t / radius κ l t ^ 2 * cut a t ^ 2 *
        (4*cut a t*(a/t^2) + (q₁ (scale κ l) l t *
          ((-2)/radius κ l t-alpha L))*cut a t^2)) t := by
  convert! (next_deriv hκ L ht).mul ((cut_deriv (a := a) ht.1).fun_pow 4) using 1
  ring

private theorem rate_le {b : ℝ} (hκ : 1 ≤ κ) (ht : t ∈ Ioo 0 l) (hb : |b| ≤ 2) :
    |q₁ (scale κ l) l t * (b-alpha L)| ≤ (|alpha L|+2)*speed κ l t := by
  rw [abs_mul,mul_comm]
  exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (radius_deriv_bound hκ ht)
    (abs_nonneg _) (by positivity)

theorem first_factor (hK : 1 ≤ K) (hδ : 0 < δ) (hκ : threshold K L δ ≤ κ)
    (hl : l ≤ 1) (ht : t ∈ Ioo 0 l) (ha : 0 < a) (hat : a ≤ t) :
    Factor K (first a κ L l t) (deriv (first a κ L l) t)
      (δ*theta κ L l t*radius κ l t ^ 3) := by
  have hk := one_of_threshold hκ
  have hr := radius_lower hk ht
  have h0 := zero_lt_one.trans_le hr
  have he := theta_pos κ L l t
  rw [(first_deriv hk a L ht).deriv,first]
  refine split_factor (L := L) hK (speed_lower hk hl ht) (by positivity) (cut_mem ha hat)
    (by norm_num) (cut_deriv_bound hk ht ha hat) (rate_le hk ht ?_) ?_
  · rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*radius κ l t))]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (speed_sq hδ hκ ht) (by positivity)).trans ?_
  apply le_of_eq
  calc
    _ = δ * theta κ L l t * radius κ l t ^ 2 * Real.sqrt (radius κ l t)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt h0.le]; ring

theorem second_factor (hK : 1 ≤ K) (hδ : 0 < δ) (hκ : threshold K L δ ≤ κ)
    (hl : l ≤ 1) (ht : t ∈ Ioo 0 l) (ha : 0 < a) (hat : a ≤ t) :
    Factor K (second a κ L l t) (deriv (second a κ L l) t)
      (δ*first a κ L l t) := by
  have hk := one_of_threshold hκ
  have hr := radius_lower hk ht
  have h0 := zero_lt_one.trans_le hr
  have he := theta_pos κ L l t
  rw [(second_deriv hk a L ht).deriv,second,show (4:ℕ) = 2+2 by rfl,pow_add,← mul_assoc]
  refine split_factor (L := L) hK (speed_lower hk hl ht) (by positivity) (cut_mem ha hat)
    (by norm_num) (cut_deriv_bound hk ht ha hat) (rate_le hk ht ?_) ?_
  · rw [abs_div,abs_neg,abs_of_pos h0,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ h0).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (speed_sq hδ hκ ht) (by positivity)).trans ?_
  unfold first
  apply le_of_eq
  field_simp

theorem Factor.le {P P' R : ℝ} (h : Factor K P P' R) (hK : 1 ≤ K) : P ≤ R := by
  have hp := h.pos
  have hh : P^2 ≤ P*R := (pow_le_pow_left₀ hp
    ((le_mul_of_one_le_left hp (show 1 ≤ K+1 by linarith)).trans
      (le_add_of_nonneg_left (abs_nonneg P'))) 2).trans h.bound
  by_contra! hr
  nlinarith only [mul_pos (h.rhs.trans_lt hr) (sub_pos.mpr hr),hh]

theorem second_lower (κ L l : ℝ) (ha : 0 < a) (hat : 2*a ≤ t) :
    theta κ L l t / radius κ l t ^ 2 ≤ 16 * second a κ L l t := by
  have he := theta_pos κ L l t
  have h : 1 ≤ 16*cut a t ^ 4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) (cut_lower ha hat) 4]
  rw [second,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) h

end NavierStokes.Linear.Weighted
