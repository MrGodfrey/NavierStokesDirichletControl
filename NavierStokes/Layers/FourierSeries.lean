module

public import NavierStokes.Layers.FourierIntegral
import Mathlib.Tactic.Ring

/-! # Finite linear combinations of decaying exponential polynomials

Inductive generation lets addition and multiplication keep repeated
exponents without a separate enumeration of distinct poles.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate

namespace NavierStokes.Layers

inductive Damped : (ℝ → ℂ) → Prop
  | basis {μ : ℂ} (hμ : 0 < μ.re) (k : ℕ) : Damped (atom μ k)
  | add {f g} : Damped f → Damped g → Damped (fun z => f z + g z)
  | scale {f} (c : ℂ) : Damped f → Damped (fun z => c * f z)

namespace Damped

variable {f g : ℝ → ℂ}

theorem damped {μ : ℂ} (hμ : 0 < μ.re) : Damped (damp μ) := by
  simpa only [atom_zero] using basis hμ 0

theorem zero : Damped (fun _ => 0) := by
  simpa only [zero_mul] using scale 0 (basis (μ := 1) (by simp) 0)

theorem neg (h : Damped f) : Damped (fun z => -f z) := by
  simpa only [neg_one_mul] using scale (-1) h

theorem sub (hf : Damped f) (hg : Damped g) : Damped (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smooth (h : Damped f) : ContDiff ℝ ∞ f := by
  induction h with
  | basis _ _ => exact atom_smooth _ _
  | add _ _ ih ik => exact ih.add ik
  | scale c _ ih => exact (contDiff_const (c := c)).mul ih

theorem derivative (h : Damped f) : Damped (deriv f) := by
  induction h with
  | @basis μ hμ k =>
    rw [show deriv (atom μ k) = _ from funext (fun z => (atom_deriv μ k z).deriv)]
    exact (scale (k:ℂ) (basis hμ (k-1))).sub (scale μ (basis hμ k))
  | @add f g hf hg ih ik =>
    rw [show deriv (fun z => f z + g z) = (fun z => deriv f z + deriv g z) from
      funext fun z => (((hf.smooth.differentiable (by simp) z).hasDerivAt).add
        (hg.smooth.differentiable (by simp) z).hasDerivAt).deriv]
    exact ih.add ik
  | @scale f c hf ih =>
    rw [show deriv (fun z => c * f z) = (fun z => c * deriv f z) from
      funext fun z => ((hf.smooth.differentiable (by simp) z).hasDerivAt.const_mul c).deriv]
    exact scale c ih

theorem iter (h : Damped f) (n : ℕ) : Damped (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivative

theorem bar (h : Damped f) : Damped (fun z => conj (f z)) := by
  induction h with
  | @basis μ hμ k =>
    simp only [atom,map_mul,map_pow,conj_ofReal,damp_conj]
    exact basis (μ := conj μ) hμ k
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | scale c _ ih => simp only [map_mul]; exact scale _ ih

theorem times_z (h : Damped f) : Damped (fun z : ℝ => z * f z) := by
  induction h with
  | @basis μ hμ k =>
    convert basis hμ (k+1) using 1
    funext z
    rw [atom,atom,pow_succ]
    ring
  | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
  | scale c _ ih => simp_rw [mul_left_comm _ c]; exact scale _ ih

theorem mul (hf : Damped f) (hg : Damped g) : Damped (fun z => f z * g z) := by
  induction hf with
  | @basis μ hμ k =>
    induction hg with
    | @basis ν hν j =>
      have hp : 0 < (μ+ν).re := add_pos hμ hν
      convert basis hp (k+j) using 1
      funext z
      rw [atom,atom,atom,damp_add,pow_add]
      ring
    | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
    | scale c _ ih => simp_rw [mul_left_comm _ c]; exact scale _ ih
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik
  | scale c _ ih => simp only [mul_assoc]; exact scale c ih

theorem integrable (h : Damped f) : IntegrableOn f (Ioi 0) := by
  induction h with
  | basis hμ k => exact atom_integrable hμ k
  | add _ _ ih ik => exact ih.add ik
  | scale c _ ih => exact ih.const_mul c

theorem decay (h : Damped f) : Tendsto f atTop (𝓝 0) := by
  induction h with
  | basis hμ k => exact atom_tendsto hμ k
  | add _ _ ih ik => simpa using ih.add ik
  | scale c _ ih => simpa using ih.const_mul c

end Damped
end NavierStokes.Layers
