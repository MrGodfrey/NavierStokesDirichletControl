module

public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two weighted energy inequalities for the adjoint

All quantities U, W, D and E are squared norms. W' is the derivative
of W. E is zero for the base equation and the lower-order form energy
for the differentiated equation.
-/

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace NavierStokes.Linear.Weighted

structure Test (K U W D E W' : ℝ) : Prop where
  mass : 0 ≤ U
  form : 0 ≤ W
  diss : 0 ≤ D
  lower : 0 ≤ E
  rate : W' + D ≤ K * (W+E)
  cross : W^2 ≤ 2*K*U*(W+D+E)

structure Factor (K P P' R : ℝ) : Prop where
  pos : 0 ≤ P
  rhs : 0 ≤ R
  bound : (|P'| + (K+1)*P)^2 ≤ P*R

variable {K U W D E W' P P' R : ℝ}

theorem Test.weighted (h : Test K U W D E W') (hk : 1 ≤ K) (hp : Factor K P P' R) :
    P'*W + P*W' + 1/2*P*(W+D) ≤ (K+1)*P*E + K*R*U := by
  have hK := zero_le_one.trans hk
  have hu := h.mass
  have hw := h.form
  have hd := h.diss
  have he := h.lower
  have hP := hp.pos
  have hr := hp.rhs
  have hb : (|P'|+(K+1)*P)*W ≤ 1/2*P*(W+D+E) + K*R*U := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul hp.bound h.cross (sq_nonneg W) (by positivity)).trans ?_
    nlinarith only [sq_nonneg (1/2*P*(W+D+E) - K*R*U)]
  linarith only [hb,mul_le_mul_of_nonneg_left h.rate hP,
    mul_le_mul_of_nonneg_right (le_abs_self P') hw,mul_nonneg hP he,mul_nonneg hP hd]

variable {V V' F Q Q' δ θ r : ℝ}

theorem combine (h : Test K U W D 0 W') (g : Test K D V F W V')
    (hk : 1 ≤ K) (hδ : 0 ≤ δ) (hsmall : (K+1)*δ ≤ 1/4)
    (hp : Factor K P P' (δ*θ*r^3)) (hq : Factor K Q Q' (δ*P)) (hle : Q ≤ δ*P) :
    (P'*W + P*W') + (Q'*V + Q*V') + 1/4*Q*(W+D+V+F) ≤
      K*δ*(θ*r^3*U) := by
  have hP := hp.pos
  have hQ := hq.pos
  have hw := h.form
  have hd := h.diss
  have hv := g.form
  have hf := g.diss
  have hK := zero_le_one.trans hk
  have hqp : Q ≤ P := hle.trans (mul_le_of_le_one_left hP (by nlinarith))
  have hh : (K+1)*Q*W ≤ 1/4*P*W := by
    apply mul_le_mul_of_nonneg_right _ hw
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ K+1)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall hP
  have h' : K*(δ*P)*D ≤ 1/4*P*D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : K*δ ≤ 1/4) hP) hd
  linarith only [h.weighted hk hp,g.weighted hk hq,hh,h',
    mul_le_mul_of_nonneg_right hqp (add_nonneg hw hd),mul_nonneg hQ (add_nonneg hv hf)]

theorem combine_bound (h : Test K U W D 0 W') (g : Test K D V F W V')
    (hk : 1 ≤ K) (hδ : 0 ≤ δ) (hsmall : (K+1)*δ ≤ 1/4)
    (hp : Factor K P P' (δ*θ*r^3)) (hq : Factor K Q Q' (δ*P)) (hle : Q ≤ δ*P)
    (hl : θ/r^2 ≤ 16*Q) :
    θ/r^2*(W+D+V+F) + 64*((P'*W+P*W') + (Q'*V+Q*V')) ≤
      64*K*δ*(θ*r^3*U) := by
  have hn := add_nonneg (add_nonneg (add_nonneg h.form h.diss) g.form) g.diss
  linarith only [combine h g hk hδ hsmall hp hq hle,mul_le_mul_of_nonneg_right hl hn]

end NavierStokes.Linear.Weighted
