module

public import NavierStokes.BoundaryDirection.WaveTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Bounds on the sum of the heat and transport errors in the physical layer -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {A B C H M z e δ b c h : ℝ}
    {U N Z L S n Q : Point d} {DU DN DZ DL : Point d →L[ℝ] Point d}

theorem weighted_exponential (hc : 0 < c) (hz : 0 ≤ z) :
    (1+z)*Real.exp (-c*z) ≤ (1+(c/2)⁻¹)*Real.exp (-(c/2)*z) := by
  have hp : 0 < c/2 := by positivity
  have he : 1+z ≤ (1+(c/2)⁻¹)*Real.exp (c/2*z) := by
    have hh : c/2*z ≤ Real.exp (c/2*z) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp (by positivity)) ((le_inv_mul_iff₀ hp).mpr hh)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,show c/2*z + -c*z = -(c/2)*z by ring]

def collisionCost (A C H M c : ℝ) :=
  H + (2*M+A)*C + 2*(A+C)*C*(1+(c/2)⁻¹)

theorem collision_ineq (ha : 0 ≤ A) (hc : 0 ≤ C) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hh : 0 ≤ H) (hz : 0 ≤ z) (hd : δ ∈ Ioc 0 1) (he : 0 < c)
    (hQ : ‖Q + (δ⁻¹*b) • S‖ ≤ H*B^2*δ⁻¹*Real.exp (-h*z))
    (hU : ‖U‖ ≤ M) (hDU : ‖DU‖ ≤ M)
    (hZ : ‖Z‖ ≤ A*B*(Real.sqrt δ)⁻¹)
    (hDZ : ‖DZ‖ ≤ A*B*(Real.sqrt δ)⁻¹)
    (hZ' : |⟪n,Z⟫ - b| ≤ A*B*Real.sqrt δ*(1+z))
    (hS : ‖S‖ ≤ C*B*(Real.sqrt δ)⁻¹*Real.exp (-c*z))
    (hL' : |⟪n,L⟫| ≤ C*B*Real.sqrt δ*Real.exp (-c*z))
    (hN : ‖N‖ ≤ C*B^2*Real.exp (-c*z))
    (hDL : ∀ w, ‖DL w - (δ⁻¹*⟪n,w⟫) • S‖ ≤ C*B*(Real.sqrt δ)⁻¹*Real.exp (-c*z)*‖w‖)
    (hDN : ∀ w, ‖DN w‖ ≤ C*B^2*δ⁻¹*Real.exp (-c*z)*‖w‖)
    (hL : ‖L‖ ≤ C*B*(Real.sqrt δ)⁻¹*Real.exp (-c*z)) :
    ‖Q + DU N + DN U + DZ L + DL (Z+L)‖ ≤
      collisionCost A C H M c*B^2*δ⁻¹*Real.exp (-(min h (c/2))*z) := by
  have hs : Real.exp (-c*z) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) hz)⟩
  have h₁ := regular_transport ha hc hm hb hs.1 hd hU hDU hN hDN hDZ hL
  have h₂ := fast_transport ha hc hb hs hz hd.1 hZ hZ' hL hL' hS hDL
  have h₃ (w : ℝ) (hw : min h (c/2) ≤ w) :
      Real.exp (-w*z) ≤ Real.exp (-(min h (c/2))*z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw) hz)
  have hp := hd.1
  have hx := hQ.trans (mul_le_mul_of_nonneg_left (h₃ h (min_le_left ..)) (by positivity))
  have hy := h₁.trans (mul_le_mul_of_nonneg_left
    (h₃ c ((min_le_right ..).trans (half_le_self he.le))) (by positivity))
  have hl := (weighted_exponential he hz).trans
    (mul_le_mul_of_nonneg_left (h₃ _ (min_le_right ..)) (by positivity))
  have hw := h₂.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [show Q + DU N + DN U + DZ L + DL (Z+L) =
    Q + (δ⁻¹*b) • S + (DU N + DN U + DZ L) + (DL (Z+L) - (δ⁻¹*b) • S) by abel]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add hx hy)) hw).trans (le_of_eq ?_))
  unfold collisionCost
  ring

end NavierStokes.BoundaryDirection
