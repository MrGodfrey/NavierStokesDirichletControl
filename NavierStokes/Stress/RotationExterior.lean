module

public import NavierStokes.Stress.RotationBounds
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

include h he h₁ ht hx in
theorem Bounds.extra_size : size (extra F P (ε^2) ε t) x ≤ (2*M)*ε^3 := by
  have hm := h.nonneg
  rw [extra,Pi.add_apply,Pi.smul_apply]
  apply (size_add (A := ε⁻¹ • fast (mixCorrection F) (ε^2) t) (B := fast (B.correction P) (ε^2) t) (((fast_smooth _ _).slice t).const_smul ε⁻¹) ((fast_smooth _ _).slice t) x).trans
  rw [size_scale ((fast_smooth _ _).slice t),abs_of_pos (inv_pos.mpr he)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (h.mix _ t ht x hx) (inv_nonneg.mpr he.le))
    (h.corr _ t ht x hx)).trans
  calc
    _ = M*ε^3 + (M*ε^3)*ε := by field_simp
    _ ≤ _ := by linarith [mul_le_of_le_one_right (show 0 ≤ M*ε^3 by positivity) h₁]

include h ht hx in
theorem Bounds.repair : size (S.R t) x ≤ M*ε^2 :=
  (repair_size S ht hx).trans (mul_le_mul_of_nonneg_right h.large (sq_nonneg _))

include h h₁ he ht hx in
theorem Bounds.signal_size : size (Z S t) x ≤ 2*M := by
  apply (size_add ((spinSignal_regular _ _).slice t) (Regular.slice S.repair t) x).trans
  rw [two_mul]
  exact add_le_add (h.sig _ _ ht _ hx) ((h.repair S ht hx).trans
    (mul_le_of_le_one_right h.nonneg (pow_le_one₀ he.le h₁)))

include h hu he h₁ ht hx in
theorem Bounds.base_size : size (base S ε t) x ≤ (3*M)*ε⁻¹ := by
  rw [base,Pi.add_apply,Pi.smul_apply]
  apply (size_add (B := ε⁻¹ • Z S t) (hu.slice t) (((Z_regular S).slice t).const_smul ε⁻¹) x).trans
  rw [size_scale ((Z_regular S).slice t),abs_of_pos (inv_pos.mpr he)]
  apply (add_le_add (h.bg _ ht _ hx) (mul_le_mul_of_nonneg_left (h.signal_size S he h₁ ht hx)
    (inv_nonneg.mpr he.le))).trans
  linarith [le_mul_of_one_le_right h.nonneg (one_le_inv₀ he |>.mpr h₁)]

include h hu he h₁ ht hx in
theorem Bounds.ext_size : size (extFlow S P ε t) x ≤ (5*M)*ε⁻¹ := by
  have hm := h.nonneg
  rw [extFlow,Pi.add_apply]
  apply (size_add ((base_regular S ε hu).slice t) ((extra_regular _ _ _ _).slice t) x).trans
  apply (add_le_add (h.base_size S hu he h₁ ht hx) (h.extra_size he h₁ ht hx)).trans
  linarith [mul_le_mul_of_nonneg_left ((pow_le_one₀ he.le h₁ (n := 3)).trans
    ((one_le_inv₀ he).mpr h₁)) hm]

include h hu he h₁ ht hx in
theorem Bounds.scaled_ext : size (ε • extFlow S P ε t) x ≤ 5*M := by
  rw [size_scale ((extFlow_regular S P ε hu).slice t),abs_of_pos he]
  apply (mul_le_mul_of_nonneg_left (h.ext_size S hu he h₁ ht hx) he.le).trans
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ he.ne',mul_one]

include h he ht in
theorem Bounds.ext_normal (hQ : Q ⊆ D.carrier) (hw : EqOn (U t) 0 (frontier D.carrier))
    {y : Point 3} (hy : y ∈ frontier D.carrier) :
    |⟪D.normal y,(ε • extFlow S P ε t) y⟫| ≤ 5*M * ε^2 := by
  simp only [extFlow,base,extra,Z,Pi.smul_apply,Pi.add_apply,show U t y = 0 from hw hy,
    B.correction_wall P hQ _ _ hy,zero_add,add_zero,smul_add,smul_inv_smul₀ he.ne',
    inner_add_right,spinSignal_tangent B _ _ hy,mixCorrection_tangent F _ _ hy]
  apply (abs_real_inner_le_norm _ _).trans
  rw [D.normal_unit hy,one_mul]
  exact ((size_fst _ _).trans (h.repair S ht (frontier_subset_closure hy))).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.nonneg]) (sq_nonneg _))

end
end NavierStokes.Stress.Rotation
