module

public import NavierStokes.Layers.FourierDamping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decaying square root and the algebraic coefficients in (moments) -/

@[expose] public section
noncomputable section

open Complex
open scoped ComplexConjugate

namespace NavierStokes.Layers

variable {n : ℕ}

def root (n : ℕ) := (1 + I) * (Real.sqrt (n/2) : ℝ)

theorem root_pos (hn : 0 < n) : 0 < (root n).re := by
  simp [root]
  positivity

theorem root_ne (hn : 0 < n) : root n ≠ 0 := fun he => by
  have h := root_pos hn
  simp [he] at h

theorem root_sq (n : ℕ) : root n ^ 2 = n * I := by
  rw [root,mul_pow,← ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rw [add_sq,I_sq]
  ring

theorem root_conj_sq (n : ℕ) : (conj (root n)) ^ 2 = -(n * I) := by
  rw [← map_pow,root_sq,map_mul,map_natCast,conj_I,mul_neg]

theorem root_sum_sq (n : ℕ) : (root n + conj (root n)) ^ 2 = 2*n := by
  simp only [root,map_add,map_mul,map_one,conj_I,conj_ofReal,← add_mul]
  rw [mul_pow,← ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem root_ratio (hn : 0 < n) : conj (root n) / root n = -I := by
  rw [div_eq_iff (root_ne hn)]
  simp only [root,map_mul,map_add,map_one,conj_I,conj_ofReal]
  rw [← mul_assoc,mul_add,mul_one,neg_mul,I_mul_I]
  ring

theorem first_coefficient (hn : 0 < n) :
    (1/2:ℝ) * (-(1 / (root n)^2) - 1 / (conj (root n))^2 +
      1 / (root n + conj (root n))^2).re = 1 / (4*n) := by
  rw [root_sq,root_conj_sq,root_sum_sq,div_neg,sub_neg_eq_add,neg_add_cancel,zero_add]
  rw [show (1 : ℂ)/(2*n) = ↑((1 : ℝ)/(2*n)) by push_cast; rfl,ofReal_re]
  field_simp
  norm_num

theorem second_coefficient (hn : 0 < n) :
    -(1/2:ℝ) * (conj (root n) * (2 / (conj (root n))^3) -
      conj (root n) / root n * (1/(conj (root n))^2 -
        1 / (root n + conj (root n))^2)).re = 1 / (2*n) := by
  have h₁ : conj (root n) ≠ 0 := by simpa using root_ne hn
  have h₂ : conj (root n) * (2 / (conj (root n))^3) = 2 / (conj (root n))^2 := by
    field_simp
  rw [h₂,root_conj_sq,root_sum_sq,root_ratio hn]
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h₃ : (2:ℂ)/(-(n*I)) - -I * (1/(-(n*I)) - 1/(2*n)) =
      (-1 + (3/2)*I) * ↑((1:ℝ)/n) := by
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
    ring
  rw [h₃,mul_re,ofReal_re,ofReal_im]
  norm_num
  field_simp

end NavierStokes.Layers
