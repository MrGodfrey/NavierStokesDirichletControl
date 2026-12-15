module

public import NavierStokes.Stress.RotationForce
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} {B : Data D I Q} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
  {J : Type} [Fintype J] {c : FourierSum 3 J} (S : B.Layer T a b c δ C κ)

theorem repair_wall_bound (ht : t ∈ Icc a b) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    ‖S.R t x‖ ≤ C*δ :=
  le_on_closure (f := fun y => ‖S.R t y‖) (g := fun _ => C*δ)
    (fun y hy => (le_add_of_nonneg_right (norm_nonneg _)).trans (S.small t ht y hy))
    (Regular.slice S.repair t).continuous.norm.continuousOn continuousOn_const
    (frontier_subset_closure hx)

theorem wall_bound (ht : t ∈ Icc a b) {x : Point 3} (hx : x ∈ frontier D.carrier)
    {K M : ℝ} (hK : ‖field p x‖ ≤ K)
    (hM : ‖B.A t (angle δ t) x‖ ≤ M) :
    |⟪Z S t x,field p x⟫ * ⟪D.normal x,Z S t x⟫ -
      δ * (⟪B.A t (angle δ t) x,field p x⟫ * B.normal t (angle δ t) x)| ≤
      (M*K*C + C*K*C)*δ^2 := by
  have hR := repair_wall_bound S ht hx
  have hN : |⟪D.normal x,S.R t x⟫| ≤ C*δ := by
    apply (abs_real_inner_le_norm _ _).trans
    rwa [D.normal_unit hx,one_mul]
  have ha := (abs_real_inner_le_norm _ _).trans (mul_le_mul hM hK (norm_nonneg _)
    ((norm_nonneg _).trans hM))
  have hb := (abs_real_inner_le_norm _ _).trans (mul_le_mul hR hK (norm_nonneg _)
    ((norm_nonneg _).trans hR))
  rw [Z,Pi.add_apply,Pi.add_apply,inner_add_left,inner_add_right,spinSignal_tangent _ _ _ hx,
    zero_add,spinSignal,add_mul,add_sub_right_comm,mul_left_comm δ,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul ha (normal_approx S ht hx) (abs_nonneg _)
    ((abs_nonneg _).trans ha)) (mul_le_mul hb hN (abs_nonneg _) ((abs_nonneg _).trans hb))).trans
  exact le_of_eq (by ring)

theorem estimate_wallMoment (p : Point 3) (ht : t ∈ Icc a b)
    {K M : ℝ} (hK : ∀ x ∈ frontier D.carrier, ‖field p x‖ ≤ K)
    (hM : ∀ x ∈ frontier D.carrier, ‖B.A t (angle δ t) x‖ ≤ M) :
    |wallMoment D p (Z S t) - δ * B.pulseMoment p t (angle δ t)| ≤
      ((M*K*C + C*K*C)*δ^2 * D.surface.real univ) / (Area.surfaceScale 3 : ℝ) := by
  have ha := (Z_regular S).slice t
  have hi := integrable_on_support D.compact_boundary D.ae_boundary
    ((ha.continuous.inner (𝕜 := ℝ) (field p).continuous).continuousOn.mul
      (D.normal_continuousOn.inner (𝕜 := ℝ) ha.continuous.continuousOn))
  have hj := wallIntegral (D := D) (((B.A_smooth t (angle δ t)).continuous.inner (𝕜 := ℝ)
    (field p).continuous).mul (B.normal_continuous t (angle δ t)))
  erw [wallMoment,B.pulseMoment_eq,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)),← integral_const_mul,
    ← integral_sub hi (hj.const_mul _)]
  apply div_le_div_of_nonneg_right _ (NNReal.coe_nonneg _)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (D.ae_boundary.mono fun x hx =>
    (Real.norm_eq_abs _).le.trans (wall_bound S ht hx (hK x hx) (hM x hx)))


theorem uniform_wall_discrepancy (B : Data D I Q) (p : Point 3) (a b : ℝ) (C : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∀ S : B.Layer T a b c δ C κ, ∀ t ∈ Icc a b,
      |δ⁻¹ * wallMoment D p (Z S t) - B.pulseMoment p t (angle δ t)| ≤ H*δ := by
  obtain ⟨K,hK⟩ := D.compact_boundary.exists_bound_of_continuousOn (field p).continuous.continuousOn
  obtain ⟨M,hM,hm⟩ := spinSignal_size B a b
  let H := (M*K*C + C*K*C)*D.surface.real univ / (Area.surfaceScale 3 : ℝ)
  refine ⟨|H|,abs_nonneg _,?_⟩
  intro δ hδ S t ht
  have he := estimate_wallMoment S p ht hK fun x hx =>
    (size_fst _ _).trans (hm δ t ht x (frontier_subset_closure hx))
  apply le_of_mul_le_mul_left _ hδ
  rw [show δ * |δ⁻¹ * wallMoment D p (Z S t) - B.pulseMoment p t (angle δ t)| = |δ * (δ⁻¹ * wallMoment D p (Z S t) - B.pulseMoment p t (angle δ t))| by rw [abs_mul,abs_of_pos hδ]]
  rw [mul_sub,mul_inv_cancel_left₀ hδ.ne']
  apply he.trans
  calc
    _ = δ * (H*δ) := by unfold H;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le) hδ.le

end
end NavierStokes.Stress.Rotation
