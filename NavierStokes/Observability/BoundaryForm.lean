module

public import NavierStokes.Observability.WallJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Coercivity of the boundary quadratic form

The favorable cubic term controls the product of the pressure trace
with the tangential remainder. The estimate loses one inverse power
of r on the wall, before division by the bulk gradient coefficient.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M r g h J k : ℝ}

private theorem young_cross {a b c : ℝ} (ha : 0 < a) (hc : c^2 ≤ a*b) (x y : ℝ) :
    2*c*x*y ≤ a*x^2 + b*y^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [sq_nonneg (a*x-c*y),mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

/-- The normal derivative and trace form after removing the tangential
gradient by a divergence-free correction. -/
def wallQuad (g h J k u N b : ℝ) :=
  2*g*N^2 + 2*g^3*u^2 - 2*h*u*N + J*u^2 - 2*k*u*b

theorem wallQuad_lower (hM : 1 ≤ M) (hr : 2*M^3 ≤ r) (hg : r/M ≤ g)
    (hh : |h| ≤ M*r) (hJ : -(M*r) ≤ J) (hk : |k| ≤ M*r) (u N b : ℝ) :
    -(M^5/r * b^2) ≤ wallQuad g h J k u N b := by
  have hM₀ := zero_lt_one.trans_le hM
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hg₀ := lt_of_lt_of_le (div_pos hr₀ hM₀) hg
  have h₁ : 1 ≤ g := by
    refine le_trans ?_ hg
    rw [le_div_iff₀ hM₀]
    have h₂ : M^1 ≤ M^3 := pow_le_pow_right₀ hM (by decide)
    rw [pow_one] at h₂
    linarith
  have h₂ : M*r ≤ g^2/2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_pos hr₀ hM₀).le hg 2) (by norm_num : (0:ℝ) ≤ 2))
    field_simp
    linarith only [hr]
  have h₃ : h^2 ≤ 2*g*(g^3/2) := by
    rw [show 2*g*(g^3/2) = (g^2)^2 by ring,← sq_abs h]
    exact pow_le_pow_left₀ (abs_nonneg h) (hh.trans (by linarith [sq_nonneg g])) 2
  have h₄ : -(g^3/2) ≤ J := by
    have h₅ : g^2 ≤ g^3 := pow_le_pow_right₀ h₁ (by decide)
    linarith only [hJ,h₂,h₅]
  have h₅ : k^2 ≤ g^3*(M^5/r) := by
    rw [← sq_abs k]
    refine le_trans (pow_le_pow_left₀ (abs_nonneg k) hk 2) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_pos hr₀ hM₀).le hg 3) (show 0 ≤ M^5/r by positivity))
    exact le_of_eq (by field_simp)
  unfold wallQuad
  linarith only [young_cross (by positivity) h₃ N u,young_cross (by positivity) h₅ u b,
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg u)]

private theorem tangential {z P n : Point d} {E b : ℝ} (hn : ‖n‖ = 1)
    (hz : z = E • P + b • n) :
    ⟪n,z⟫^2 - ‖z‖^2 = E^2 * (⟪n,P⟫^2 - ‖P‖^2) := by
  rw [← real_inner_self_eq_norm_sq z,hz]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm P n,real_inner_self_eq_norm_sq,hn,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private theorem normal_flux {u a V H : Point d → ℝ} {x n : Point d}
    (hn : ‖n‖ = 1) (ha : gradient a x = g • n) (hV : V x = -g^2) :
    let N := ⟪n,gradient u x⟫
    ⟪n,flux u 0 a V H x⟫ =
      wallQuad g (H x) (fderiv ℝ H x n) 0 (u x) N 0 +
      2*g*(N^2 - ‖gradient u x‖^2) := by
  simp only [flux,Pi.add_apply,inner_add_right,real_inner_smul_right,
    mult,energy,Pi.zero_apply,dot,ha,hV,real_inner_comm (gradient u x) n,
    real_inner_self_eq_norm_sq,hn,wallQuad]
  rw [real_inner_comm (gradient H x) n,inner_gradient_left (f := H)]
  ring

/-- A divergence-free wall correction cancels the tangential gradient
exactly, leaving a trace times the lower-order wall remainder. -/
theorem corrected_flux {p η : Point d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hp : ContDiff ℝ ∞ p) (δ L r : ℝ) {x n : Point d}
    (hn : ‖n‖ = 1) (hx : η x = 0) {c : ℝ} (hc : gradient η x = -c • n) :
    let E := Real.exp (-A L r 0)
    let u := frozenU η L r p
    let H := shifted η δ L r 2 1
    let K := r * normalScale L
    ⟪n,frozenFlux η δ L r p x⟫ - 2*K*E^2 * ⟪n,wallRotation η p x⟫ =
      wallQuad (K*c) (H x) (fderiv ℝ H x n) K (u x) ⟪n,gradient u x⟫
        (E * ⟪n,wallRemainder η p x⟫) := by
  let E := Real.exp (-A L r 0)
  let u := frozenU η L r p
  let K := r * normalScale L
  have ha := phase_wall hη L r hx hc
  have hV : potential (phase η L r 2) 1 x = -(K*c)^2 := by
    rw [potential_mid hη,ha,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  have hu : u x = E * p x := by
    simp only [u,frozenU,conjugate,phase_mid,hx,E]
  have hg : gradient u x = E • gradient p x + (-u x * (K*c)) • n := by
    unfold u frozenU
    rw [conjugate_gradient (phase_regular hη L r 2) (spatial_regular hp 2) midpoint,
      Pi.add_apply,phase_mid,hx,ha,smul_smul]
  have he : ⟪n,wallRotation η p x⟫ =
      c * (⟪n,gradient p x⟫^2 - ‖gradient p x‖^2) + p x * ⟪n,wallRemainder η p x⟫ := by
    rw [wallRotation_normal hη hp,hc,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (gradient p x),real_inner_self_eq_norm_sq,hn]
    ring
  change ⟪n,flux u 0 _ _ _ x⟫ - 2*K*E^2 * ⟪n,wallRotation η p x⟫ = _
  rw [normal_flux hn ha hV,tangential hn hg,he]
  dsimp only [wallQuad]
  unfold u K E at *
  rw [hu]
  ring


end NavierStokes.Observability.Heat
