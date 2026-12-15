module

public import NavierStokes.Stress.RotationExterior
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

include h hu he h₁ ht hx in
theorem Bounds.transport_error :
    ‖smallTransport S P ε t x‖ ≤ 16*M*M*ε := by
  have hm := h.nonneg
  have ha := h.base_size S hu he h₁ ht hx
  have hb := h.extra_size he h₁ ht hx
  have hc := hb.trans (mul_le_mul_of_nonneg_left
    ((pow_le_one₀ he.le h₁).trans ((one_le_inv₀ he).mpr h₁)) (by positivity))
  rw [smallTransport,extFlow,transport_add (base_regular S ε hu) (extra_regular F P _ ε),
    add_assoc,add_sub_cancel_left,Osc.mixed]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add (size_action ha ((size_fst _ _).trans hb))
      (size_action hb ((size_fst _ _).trans ha))))
    (size_action hb ((size_fst _ _).trans hc))).trans
  calc
    _ = 16*M*M*ε^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_of_le_one_right he.le h₁)
      (by positivity)

include h he h₁ ht hx in
theorem Bounds.heat_error : ‖smallHeat (F := F) P (ε^2) ε t x‖ ≤ 2*M*ε := by
  have hm := h.nonneg
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),
    abs_of_nonneg (sq_nonneg (ε^2))]
  apply (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.slow _ _ ht _ hx)
    (sq_nonneg _)) (by positivity)) (mul_le_mul_of_nonneg_left (h.slow' _ _ ht _ hx)
      (sq_nonneg _))).trans
  calc
    _ = (ε*M)*ε^2 + (ε*M)*ε^3 := by field_simp
    _ ≤ _ := by linarith [mul_le_of_le_one_right (mul_nonneg he.le hm) (pow_le_one₀ he.le h₁ (n:=2)),
        mul_le_of_le_one_right (mul_nonneg he.le hm) (pow_le_one₀ he.le h₁ (n:=3))]

include h he ht hx in
theorem Bounds.mixed_error : ‖ε⁻¹ • Osc.mixed U S.R t x‖ ≤ 2*M*M*ε := by
  have ha := h.bg t ht x hx
  have hb := h.repair S ht hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),Osc.mixed]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (size_action ha ((size_fst _ _).trans hb))
      (size_action hb ((size_fst _ _).trans ha)))) (inv_nonneg.mpr he.le)).trans
  exact le_of_eq (by field_simp; ring)

def volumeCost (M : ℝ) := 18*M*M + 3*M

include h hu he h₁ ht hx in
theorem Bounds.bulk_error : ‖bulkError S P ε t x‖ ≤ volumeCost M * ε := by
  have htq := (h.torque _ (sq_pos_of_pos he) S t ht x hx).trans
    (mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by rw [sq];exact mul_le_of_le_one_right he.le h₁)
      h.nonneg)
  rw [bulkError]
  apply ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (h.mixed_error S he ht hx)
      (h.transport_error S hu he h₁ ht hx))) (h.heat_error he h₁ ht hx))) htq)).trans
  exact le_of_eq (by unfold volumeCost; ring)

def layerCost (M C : ℝ) := C + 5*M*C + C*(1+5*M)

include h hu he h₁ ht in
theorem Bounds.layer_error (hC : 0 < C) (hQ : Q ⊆ D.carrier) (hw : EqOn (U t) 0 (frontier D.carrier))
    (hy : x ∈ D.carrier) : ‖layerError S P ε t x‖ ≤
      layerCost M C * (ε⁻¹)^2 * envelope D κ (ε^2) x := by
  have hm := h.nonneg
  have he' := (envelope_positive D κ (ε^2) x).le
  have hL : ‖S.L t x‖ ≤ C * envelope D κ (ε^2) x :=
    (le_add_of_nonneg_right (mul_nonneg (add_nonneg Metric.infDist_nonneg (sq_nonneg _))
      (norm_nonneg _))).trans (S.size t ht x hy)
  have hr := S.transport t ht (5*M) (by positivity) (ε • extFlow S P ε t)
    (((extFlow_regular S P ε hu).slice t).const_smul ε)
    (fun _ hz => h.scaled_ext S hu he h₁ ht hz) (fun _ hz => h.ext_normal S he ht hQ hw hz) x hy
  rw [layerError]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),abs_of_nonneg (sq_nonneg ε⁻¹)]
  have hlin : ‖Osc.heat D S.L t x‖ ≤ _ := S.linear t ht x hy
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr he.le))
    (mul_le_mul_of_nonneg_left (size_action (h.ext_size S hu he h₁ ht (subset_closure hy)) hL)
      (inv_nonneg.mpr he.le))) (mul_le_mul_of_nonneg_left hr (sq_nonneg _))).trans
  have hsub := mul_le_mul_of_nonneg_right
    (show ε⁻¹ ≤ (ε⁻¹)^2 by rw [sq];exact le_mul_of_one_le_right (by positivity) ((one_le_inv₀ he).mpr h₁))
    (mul_nonneg hC.le he')
  unfold layerCost
  linarith

end
end NavierStokes.Stress.Rotation
