module

public import NavierStokes.Stress.RotationPrimitive
public import NavierStokes.Remainder.LayerNorm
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

variable {p : Point 3} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
    {B : Data D (Ioo a b) Q} {U : Field 3}

variable {F : Split B U} {P : UnitTorque D Q p} {M : ℝ}
    (h : Bounds F P T C κ M) (S : B.Layer T a b (mixCorrection F) (ε^2) C κ)
    (hu : Regular U) (he : 0 < ε) (h₁ : ε ≤ 1) (ht : t ∈ Icc a b)
    {x : Point 3} (hx : x ∈ closure D.carrier)

include ht hx h hu he h₁ in
theorem Bounds.derivative_difference :
    ‖fderiv ℝ (extFlow S P ε t) x - ε⁻¹ • fderiv ℝ (spinSignal B (ε^2) t) x‖ ≤ 4*M := by
  have hm := h.nonneg
  have hd := ((Z_regular S).slice t).differentiable (by simp) x
  have hZ : fderiv ℝ (Z S t) x =
      fderiv ℝ (spinSignal B (ε^2) t) x + fderiv ℝ (S.R t) x :=
    fderiv_add (((spinSignal_regular B _).slice t).differentiable (by simp) _)
      ((Regular.slice S.repair t).differentiable (by simp) _)
  rw [extFlow,Pi.add_apply,fderiv_add (((base_regular S ε hu).slice t).differentiable (by simp) _)
    (((extra_regular _ _ _ _).slice t).differentiable (by simp) _),base,Pi.add_apply,Pi.smul_apply,
    fderiv_add ((hu.slice t).differentiable (by simp) _) (hd.const_smul ε⁻¹),
    fderiv_const_smul hd,hZ,smul_add,add_sub_right_comm,add_sub_assoc,
    add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add ((size_snd _ _).trans (h.bg _ ht _ hx))
    (le_refl _))) ((size_snd _ _).trans (h.extra_size he h₁ ht hx))).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
  have hr := mul_le_mul_of_nonneg_left ((size_snd _ _).trans (h.repair S ht hx))
    (inv_nonneg.mpr he.le)
  rw [show ε⁻¹*(M*ε^2) = M*ε by field_simp] at hr
  linarith [mul_le_of_le_one_right hm h₁,mul_le_of_le_one_right hm (pow_le_one₀ he.le h₁ (n:=3))]

variable (hy : x ∈ D.carrier) (hC : 0 < C) (hκ : 0 < κ)

include ht hy in
theorem collar_size : ‖S.L t x‖ + D.wallDist x * ‖fderiv ℝ (S.L t) x‖ ≤
    C * envelope D κ (ε^2) x :=
  le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg ε)) (norm_nonneg _)) _) (S.size t ht x hy)

include hu in
theorem derivative_trial :
    fderiv ℝ (trial S P ε t) x = fderiv ℝ (extFlow S P ε t) x + ε⁻¹ • fderiv ℝ (S.L t) x := by
  have hd := (Regular.slice S.layer t).differentiable (by simp) x
  rw [trial,Pi.add_apply,Pi.smul_apply,fderiv_add
    (((extFlow_regular S P ε hu).slice t).differentiable (by simp) _) (hd.const_smul ε⁻¹),
    fderiv_const_smul hd]

include ht hy hC hκ he h₁ hu h in
theorem Bounds.drift {L : ℝ} (hl : D.wallDist x ≤ L) :
    ε * ‖trial S P ε t x‖ + ε * D.wallDist x * ‖fderiv ℝ (trial S P ε t) x‖ ≤
      5*M + L*(5*M) + C := by
  have hz := h.ext_size S hu he h₁ ht (subset_closure hy)
  have hw := (collar_size S ht hy).trans
    (mul_le_of_le_one_right hC.le (Osc.envelope_bound D hκ (sq_pos_of_pos he) x))
  have hr : 0 ≤ D.wallDist x := Metric.infDist_nonneg
  rw [derivative_trial S hu,trial,Pi.add_apply,Pi.smul_apply]
  apply (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) he.le)
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg he.le hr))).trans
  rw [Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left ((size_fst _ _).trans hz) _) he.le)
    (mul_le_mul_of_nonneg_left (add_le_add_left ((size_snd _ _).trans hz) _)
      (mul_nonneg he.le hr))).trans
  have hm := h.nonneg
  calc
    _ = 5*M + D.wallDist x*(5*M) + (‖S.L t x‖ + D.wallDist x*‖fderiv ℝ (S.L t) x‖) := by
      field_simp
      ring
    _ ≤ _ := add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hl (by positivity)) _) hw

include ht hy hC hκ he h₁ hu h in
theorem Bounds.wall_error :
    D.wallDist x^2 * ‖fderiv ℝ (trial S P ε t) x -
      ε⁻¹ • fderiv ℝ (spinSignal B (ε^2) t) x‖ ≤ 4*M * D.wallDist x^2 + C*(2/κ)*ε := by
  have hr : 0 ≤ D.wallDist x := Metric.infDist_nonneg
  have hw := (le_add_of_nonneg_left (norm_nonneg _)).trans (collar_size S ht hy)
  have hw' := (D.envelope_distance hκ (sq_pos_of_pos he) x).trans
    (mul_le_of_le_one_right (by positivity)
      (Osc.envelope_bound D (half_pos hκ) (sq_pos_of_pos he) x))
  rw [derivative_trial S hu,add_sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
  rw [mul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),mul_comm (4*M)]
  apply add_le_add (mul_le_mul_of_nonneg_left
    (h.derivative_difference S hu he h₁ ht (subset_closure hy)) (sq_nonneg _))
  calc
    _ = (ε⁻¹ * D.wallDist x) * (D.wallDist x * ‖fderiv ℝ (S.L t) x‖) := by ring
    _ ≤ (ε⁻¹ * D.wallDist x) * (C * envelope D κ (ε^2) x) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (ε⁻¹*C) * (D.wallDist x * envelope D κ (ε^2) x) := by ring
    _ ≤ (ε⁻¹*C) * ((2/κ)*ε^2) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by field_simp

end
end NavierStokes.Stress.Rotation
