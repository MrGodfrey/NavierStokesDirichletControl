module

public import NavierStokes.BoundaryDirection.WaveVanish
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Transport of a thin layer by the fast velocity -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {A B C M z e δ b : ℝ}
    {U N Z L S n : Point d} {DU DN DZ DL : Point d →L[ℝ] Point d}

theorem fast_transport (ha : 0 ≤ A) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (he : e ∈ Icc 0 1) (hz : 0 ≤ z) (hd : 0 < δ)
    (hZ : ‖Z‖ ≤ A*B*(Real.sqrt δ)⁻¹)
    (hZ' : |⟪n,Z⟫ - b| ≤ A*B*Real.sqrt δ*(1+z))
    (hL : ‖L‖ ≤ C*B*(Real.sqrt δ)⁻¹*e)
    (hL' : |⟪n,L⟫| ≤ C*B*Real.sqrt δ*e)
    (hS : ‖S‖ ≤ C*B*(Real.sqrt δ)⁻¹*e)
    (hDL : ∀ w, ‖DL w - (δ⁻¹*⟪n,w⟫) • S‖ ≤ C*B*(Real.sqrt δ)⁻¹*e*‖w‖) :
    ‖DL (Z+L) - (δ⁻¹*b) • S‖ ≤ 2*(A+C)*C*B^2*δ⁻¹*((1+z)*e) := by
  have hp := Real.sqrt_pos.mpr hd
  have he' := he.1
  have hvel : ‖Z+L‖ ≤ (A+C)*B*(Real.sqrt δ)⁻¹ := by
    rw [add_mul,add_mul]
    exact (norm_add_le ..).trans (add_le_add hZ (hL.trans (mul_le_of_le_one_right
      (by positivity) he.2)))
  have hnormal : |⟪n,Z+L⟫-b| ≤ (A+C)*B*Real.sqrt δ*(1+z) := by
    rw [inner_add_right,add_sub_right_comm,add_mul,add_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add hZ' (hL'.trans (mul_le_mul_of_nonneg_left
      (he.2.trans (le_add_of_nonneg_right hz)) (by positivity))))
  have h₁ : ‖DL (Z+L) - (δ⁻¹*⟪n,Z+L⟫) • S‖ ≤ (A+C)*C*B^2*δ⁻¹*((1+z)*e) := by
    refine (hDL _).trans ((mul_le_mul_of_nonneg_left hvel (by positivity)).trans ?_)
    calc
      _ = (A+C)*C*B^2*δ⁻¹*e := by
        rw [show δ⁻¹ = (Real.sqrt δ)⁻¹^2 by rw [inv_pow,Real.sq_sqrt hd.le]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left he' (le_add_of_nonneg_right hz)) (by positivity)
  have h₂ : ‖(δ⁻¹*⟪n,Z+L⟫) • S - (δ⁻¹*b) • S‖ ≤ (A+C)*C*B^2*δ⁻¹*((1+z)*e) := by
    rw [← sub_smul,← mul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hd)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hnormal (by positivity)) hS
      (norm_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((δ⁻¹*⟪n,Z+L⟫) • S) _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq ?_))
  ring

theorem regular_transport (ha : 0 ≤ A) (hc : 0 ≤ C) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (he : 0 ≤ e) (hd : δ ∈ Ioc 0 1)
    (hU : ‖U‖ ≤ M) (hDU : ‖DU‖ ≤ M)
    (hN : ‖N‖ ≤ C*B^2*e) (hDN : ∀ w, ‖DN w‖ ≤ C*B^2*δ⁻¹*e*‖w‖)
    (hDZ : ‖DZ‖ ≤ A*B*(Real.sqrt δ)⁻¹) (hL : ‖L‖ ≤ C*B*(Real.sqrt δ)⁻¹*e) :
    ‖DU N + DN U + DZ L‖ ≤ (2*M+A)*C*B^2*δ⁻¹*e := by
  have hp := hd.1
  have h₁ := (DU.le_opNorm N).trans (mul_le_mul hDU hN (norm_nonneg _) hm)
  have h₂ := (hDN U).trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have h₃ := (DZ.le_opNorm L).trans (mul_le_mul hDZ hL (norm_nonneg _) (by positivity))
  have hh := (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)
  refine hh.trans ((add_le_add_left (add_le_add_left
    (le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hp).mpr hd.2)) _) _).trans ?_)
  rw [show δ⁻¹ = (Real.sqrt δ)⁻¹^2 by rw [inv_pow,Real.sq_sqrt hp.le]]
  exact le_of_eq (by ring)

end NavierStokes.BoundaryDirection
