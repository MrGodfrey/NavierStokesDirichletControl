module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The separated frequencies estimate in §6.1

For t = √n z / √2, the weight in the normal derivative estimate is
2 t² exp(-t). A rational majorant makes the sum telescope, even when
the ratios are unbounded and z is zero. No dyadic decomposition or
frequency-counting constant is needed.
-/

@[expose] public section

open Finset Real

namespace NavierStokes.Layers

/-- A one-step bound adapted to doubling the argument. -/
theorem exp_weight_step {t : ℝ} (ht : 0 ≤ t) :
    2 * t ^ 2 * Real.exp (-t) ≤ 24 / (1 + t) - 24 / (1 + 2*t) := by
  have hp : 2 * t * (1 + t) * (1 + 2*t) ≤ 24 * Real.exp t := by
    have he := Real.sum_le_exp_of_nonneg ht 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith [sq_nonneg t]
  have h := mul_le_mul_of_nonneg_left hp ht
  have h₁ : 0 < 1 + t := by positivity
  have h₂ : 0 < 1 + 2*t := by positivity
  have h₃ := Real.exp_pos t
  rw [Real.exp_neg]
  field_simp
  linarith only [h]

/-- Only the first N arguments are constrained. -/
theorem exp_weight_sum (N : ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsep : ∀ j, j + 1 < N → 2 * x j ≤ x (j+1)) :
    ∑ j ∈ range N, 2 * (x j)^2 * Real.exp (-x j) ≤ 24 / (1 + x 0) := by
  induction N generalizing x with
  | zero =>
    rw [sum_range_zero]
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one (hx 0))
  | succ N ih =>
    rw [sum_range_succ']
    have step := exp_weight_step (hx 0)
    have tail : ∑ j ∈ range N, 2 * (x (j+1))^2 * Real.exp (-x (j+1)) ≤
        24 / (1 + 2 * x 0) := by
      by_cases hN : N = 0
      · rw [hN, sum_range_zero]
        have := hx 0
        positivity
      · refine (ih (fun j => x (j+1)) (fun j => hx (j+1))
          (fun j hj => hsep (j+1) (by omega))).trans ?_
        have := hx 0
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (add_le_add_right (hsep 0 (by omega)) 1)
    linarith

/-- A weighted bound uniform in height, number of modes, and frequency set.
The coefficients may already include the factor 1/√n from §6.1. -/
theorem separated_frequency_sum (N : ℕ) (n : ℕ → ℕ) (a : ℕ → ℝ)
    {z κ : ℝ} (hz : 0 ≤ z) (hκ : 0 ≤ κ)
    (ha : ∀ j < N, a j ≤ κ)
    (hsep : ∀ j, j + 1 < N → 4 * n j ≤ n (j+1)) :
    ∑ j ∈ range N, a j * ((Real.sqrt (n j) * z)^2 *
      Real.exp (-(Real.sqrt (n j) * z / Real.sqrt 2))) ≤ 24 * κ := by
  let x := fun j => Real.sqrt (n j) * z / Real.sqrt 2
  have hx (j : ℕ) : 0 ≤ x j := by unfold x; positivity
  have hs (j : ℕ) (hj : j + 1 < N) : 2 * x j ≤ x (j+1) := by
    have hf : (2 : ℝ) * Real.sqrt (n j) ≤ Real.sqrt (n (j+1)) := by
      have hn : (2 : ℝ)^2 * (n j : ℝ) ≤ (n (j+1) : ℝ) := by
        norm_num
        exact_mod_cast hsep j hj
      have := Real.sqrt_le_sqrt hn
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at this
    unfold x
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf hz) (Real.sqrt_nonneg _)
  have hw (j : ℕ) : (Real.sqrt (n j) * z)^2 = 2 * (x j)^2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  calc
    _ ≤ ∑ j ∈ range N, κ * (2 * (x j)^2 * Real.exp (-x j)) := by
      apply sum_le_sum
      intro j hj
      rw [hw]
      exact mul_le_mul_of_nonneg_right (ha j (mem_range.mp hj)) (by positivity)
    _ = κ * ∑ j ∈ range N, 2 * (x j)^2 * Real.exp (-x j) := (mul_sum ..).symm
    _ ≤ κ * 24 := by
      apply mul_le_mul_of_nonneg_left _ hκ
      exact (exp_weight_sum N x hx hs).trans
        (div_le_self (by norm_num) (le_add_of_nonneg_right (hx 0)))
    _ = 24 * κ := mul_comm _ _

end NavierStokes.Layers
