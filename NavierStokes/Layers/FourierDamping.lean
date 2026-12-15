module

public import NavierStokes.Layers.FourierPhase
public import NavierStokes.Layers.CollarExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decay and moments of exponential-polynomial half-line profiles -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate

namespace NavierStokes.Layers

variable {μ : ℂ} {z : ℝ}

def damp (μ : ℂ) (z : ℝ) := Complex.exp (-μ*z)

def atom (μ : ℂ) (k : ℕ) (z : ℝ) := (z:ℂ)^k * damp μ z

@[simp] theorem damp_zero (μ : ℂ) : damp μ 0 = 1 := by simp [damp]

theorem damp_add (a b : ℂ) (z : ℝ) : damp (a+b) z = damp a z * damp b z := by
  rw [damp,damp,damp,neg_add,add_mul,Complex.exp_add]

theorem damp_conj (μ : ℂ) (z : ℝ) : conj (damp μ z) = damp (conj μ) z := by
  simp [damp,← Complex.exp_conj]

theorem damp_deriv (μ : ℂ) (z : ℝ) :
    HasDerivAt (damp μ) (-μ * damp μ z) z := by
  have h := (((hasDerivAt_id' z).ofReal_comp).const_mul (-μ)).cexp
  rw [Complex.ofReal_one,mul_one,mul_comm] at h
  exact h

theorem atom_smooth (μ : ℂ) (k : ℕ) : ContDiff ℝ ∞ (atom μ k) := by
  change ContDiff ℝ ∞ (fun z => ofRealCLM z ^ k * Complex.exp (-μ * ofRealCLM z))
  fun_prop

@[simp] theorem atom_zero (μ : ℂ) : atom μ 0 = damp μ := by
  funext s
  simp [atom]

theorem atom_deriv (μ : ℂ) (k : ℕ) (z : ℝ) :
    HasDerivAt (atom μ k) (k * atom μ (k-1) z - μ * atom μ k z) z := by
  have h := ((hasDerivAt_id' z).ofReal_comp.pow k).mul (damp_deriv μ z)
  rw [show (k:ℂ) * atom μ (k-1) z - μ * atom μ k z =
    (k * (z:ℂ)^(k-1)* (↑(1:ℝ) : ℂ)) * damp μ z + (z:ℂ)^k * (-μ * damp μ z)
    by unfold atom; push_cast; ring]
  exact h

theorem atom_norm (μ : ℂ) (k : ℕ) (hz : 0 ≤ z) :
    ‖atom μ k z‖ = z^k * Real.exp (-μ.re*z) := by
  simp [atom,damp,norm_pow,Complex.norm_exp,abs_of_nonneg hz]

theorem atom_exp_bound (hμ : 0 < μ.re) (k : ℕ) (hz : 0 ≤ z) :
    ‖atom μ k z‖ ≤ (k.factorial : ℝ) / (μ.re/2)^k * Real.exp (-(μ.re/2)*z) := by
  have hh : 0 < μ.re / 2 := half_pos hμ
  have hp := Real.pow_div_factorial_le_exp (μ.re/2*z) (by positivity) k
  have hm := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp hp) (Real.exp_pos (-μ.re*z)).le
  rw [mul_pow,mul_assoc,mul_comm (Real.exp _) (k.factorial:ℝ),mul_assoc,← Real.exp_add,
    show μ.re/2*z + -μ.re*z = -(μ.re/2)*z by ring] at hm
  rw [atom_norm μ k hz,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact hm

theorem atom_integrable (hμ : 0 < μ.re) (k : ℕ) :
    IntegrableOn (atom μ k) (Ioi 0) := by
  apply ((exp_tail (half_pos hμ) 0).1.const_mul ((k.factorial:ℝ)/(μ.re/2)^k)).mono'
    (atom_smooth μ k).continuous.aestronglyMeasurable
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => atom_exp_bound hμ k (le_of_lt hs)

theorem atom_tendsto (hμ : 0 < μ.re) (k : ℕ) :
    Tendsto (atom μ k) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hμ)))).const_mul
      ((k.factorial:ℝ)/(μ.re/2)^k)
  rw [mul_zero] at h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun _ hs => atom_exp_bound hμ k hs) h)

theorem atom_integral_relation (hμ : 0 < μ.re) (k : ℕ) :
    μ * (∫ z in Ioi 0, atom μ k z) =
      k * (∫ z in Ioi 0, atom μ (k-1) z) + atom μ k 0 := by
  have hi := (atom_integrable hμ (k-1)).const_mul (k:ℂ)
  have hj := (atom_integrable hμ k).const_mul μ
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun z _ => atom_deriv μ k z) (hi.sub hj) (atom_tendsto hμ k)
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,zero_sub] at h
  exact (sub_eq_iff_eq_add'.mp h).symm ▸ by abel

theorem atom_integral (hμ : 0 < μ.re) (k : ℕ) :
    (∫ z in Ioi 0, atom μ k z) = (k.factorial : ℂ) / μ^(k+1) := by
  have h0 : μ ≠ 0 := fun h => by simp [h] at hμ
  induction k with
  | zero =>
    have h := atom_integral_relation hμ 0
    simp only [Nat.cast_zero,zero_mul,zero_add,atom_zero,damp_zero] at h
    rw [atom_zero,Nat.factorial_zero,Nat.cast_one,pow_one,eq_div_iff h0,mul_comm]
    exact h
  | succ k ih =>
    have h := atom_integral_relation hμ (k+1)
    rw [Nat.add_sub_cancel,ih,show atom μ (k+1) 0 = 0 by simp [atom],add_zero] at h
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,eq_div_iff (mul_ne_zero (pow_ne_zero _ h0) h0),
      mul_comm (μ^(k+1)),← mul_assoc,mul_comm _ μ,h]
    field_simp

end NavierStokes.Layers
