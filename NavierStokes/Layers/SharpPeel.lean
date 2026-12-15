module

public import NavierStokes.Layers.SmallResponse
public import NavierStokes.Layers.Separated
import Mathlib.Tactic.FieldSimp

/-! # The uniform contribution of separated oscillatory normal derivatives -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

theorem root_norm (n : ℕ) : ‖root n‖ = Real.sqrt n := by
  have h := congrArg norm (root_sq n)
  rw [norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_natCast] at h
  rw [← Real.sqrt_sq (norm_nonneg (root n)),h]

theorem dz_peel_bound {n : ℕ} (hn : 0 < n) (z θ : ℝ) :
    ‖dz (peel n (-1)) z θ‖ ≤ Real.sqrt n * Real.exp (-(Real.sqrt n * z / Real.sqrt 2)) := by
  rw [dz_peel hn,neg_neg,one_mul,peel,mode,wave]
  apply (Complex.abs_re_le_norm _).trans
  have h : (root n).re = Real.sqrt n / Real.sqrt 2 := by
    simp [root,Real.sqrt_div (Nat.cast_nonneg n) 2]
  rw [norm_mul,norm_mul,root_norm,show ‖phase n θ‖ = 1 by simp [phase,Complex.norm_exp],
    mul_one,damp,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,h,neg_mul]
  rw [div_mul_eq_mul_div]

theorem dz_peel_weight {n : ℕ} (hn : 0 < n) (z θ a : ℝ) (ha : 0 ≤ a) :
    z^2 * (‖dz (peel n (-1)) z θ‖ * a) ≤
      (a / Real.sqrt n) * ((Real.sqrt n * z)^2 * Real.exp (-(Real.sqrt n * z / Real.sqrt 2))) := by
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (dz_peel_bound hn z θ) ha) (sq_nonneg z)).trans
  have h : 0 < Real.sqrt (n : ℝ) := by positivity
  exact le_of_eq (by field_simp)

theorem separated_peel_sum {N : ℕ} {n : Fin N → ℕ} (hn : ∀ i, 0 < n i)
    (hsep : ∀ i j, i < j → 4 * n i ≤ n j) (a : Fin N → ℝ) {κ z : ℝ} (θ : ℝ)
    (hz : 0 ≤ z) (hk : 0 ≤ κ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j / Real.sqrt (n j) ≤ κ) :
    ∑ j, z^2 * (‖dz (peel (n j) (-1)) z θ‖ * a j) ≤ 24 * κ := by
  let u (i : ℕ) := if hi : i < N then n ⟨i,hi⟩ else 0
  let b (i : ℕ) := if hi : i < N then a ⟨i,hi⟩ / Real.sqrt (n ⟨i,hi⟩) else 0
  rw [Finset.sum_fin_eq_sum_range]
  refine le_trans ?_ (separated_frequency_sum N u b hz hk ?_ ?_)
  · apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    simpa only [u,b,dite_eq_left h] using dz_peel_weight (hn ⟨i,h⟩) z θ _ (ha ⟨i,h⟩)
  · intro j hj
    simpa only [b,dite_eq_left hj] using hb ⟨j,hj⟩
  · intro j hj
    have hj' : j < N := by omega
    simpa only [u,dite_eq_left hj,dite_eq_left hj'] using hsep ⟨j,hj'⟩ ⟨j+1,hj⟩ (by simp)

end NavierStokes.Layers
