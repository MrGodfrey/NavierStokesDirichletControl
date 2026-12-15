module

public import NavierStokes.Stress.RotationDrift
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

open Pressure Remainder

theorem residual_budget (D : Domain 3) {A Y : ℝ} (hA : 0 ≤ A) (hY : 0 ≤ Y) (hk : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {R : Force 3} (hr : Continuous R) (t : ℝ),
      (∀ x ∈ D.carrier, ‖R (t,x)‖ ≤ A * ε + Y * (ε⁻¹)^2 * envelope D κ (ε^2) x) →
      ε * ‖bodySlice D hr t‖ ≤ K ∧ lpNorm (fun x => D.wallDist x • R (t,x)) 2 D.bulk ≤ K * ε := by
  obtain ⟨L,hL,hl⟩ := D.layer_norms hk
  refine ⟨L*(A+Y),by positivity,?_⟩
  intro ε he h₁ R hr t h
  have hh : Continuous (fun x => R (t,x)) := hr.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ha,hb⟩ := hl (sq_pos_of_pos he) (mul_nonneg hA he.le)
    (mul_nonneg hY (sq_nonneg ε⁻¹)) hh h
  rw [Real.sqrt_sq he.le] at ha hb
  constructor
  · rw [bodySlice,Lp.norm_toLp]
    apply (mul_le_mul_of_nonneg_left ha he.le).trans
    calc
      _ = L*(A*ε^2 + Y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_of_le_one_right hA (pow_le_one₀ he.le h₁)) _) hL.le
  · exact hb.trans (le_of_eq (by field_simp))

include h hu in
theorem Bounds.rapid (hC : 0 < C) (hκ : 0 < κ) (hQ : Q ⊆ D.carrier)
    (hw : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier)) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ S : B.Layer T a b (mixCorrection F) (ε^2) C κ, ∀ {R : Force 3} (hr : Continuous R),
      (∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, R (t,x) = bulkError S P ε t x + layerError S P ε t x) →
      (∀ k : ℝ, C*(2/κ)*ε ≤ k → Rapid D (trial S P ε) hr a b ε W k) ∧
      ∀ t ∈ Icc a b, Inactive F t → ∀ x ∈ D.carrier,
        ‖trial S P ε t x‖ ≤ W ∧ D.wallDist x * ‖fderiv ℝ (trial S P ε t) x‖ ≤ W := by
  have hm := h.nonneg
  obtain ⟨K,hK,hk⟩ := multiplier_bounds B
  obtain ⟨L,hl⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  obtain ⟨J,hJ,hj⟩ := residual_budget D (A := volumeCost M) (Y := layerCost M C)
    (by unfold volumeCost; positivity) (by unfold layerCost; positivity) hκ
  let W := 5*M + |L| *(5*M) + C + K + J
  have hw₀ : 0 ≤ W := by unfold W; positivity
  have hl₀ := mul_nonneg (abs_nonneg L) hm
  have hw₁ : M ≤ W := by unfold W;linarith
  have hw₂ : K ≤ W := by unfold W;linarith
  have hw₃ : J ≤ W := by unfold W;linarith
  have hw₄ : 4*M ≤ W := by unfold W;linarith
  have hd (x : Point 3) (hx : x ∈ D.carrier) : D.wallDist x ≤ |L| :=
    (le_abs_self _).trans ((hl x (subset_closure hx)).trans (le_abs_self _))
  refine ⟨W,hw₀,?_⟩
  intro ε he h₁ S R hr hr'
  have hf (t : ℝ) (ht : t ∈ Ioo a b) := hj ε he h₁ hr t (by
    intro x hx
    have ht' := Ioo_subset_Icc_self ht
    rw [hr' t ht x hx]
    exact (norm_add_le _ _).trans (add_le_add
      (h.bulk_error S hu he h₁ ht' (subset_closure hx))
      (h.layer_error S hu he h₁ ht' hC hQ (hw t ht') hx)))
  have hv (t : ℝ) (ht : t ∈ Ioo a b) (x : Point 3) (hx : x ∈ D.carrier) :=
    (h.drift S hu he h₁ (Ioo_subset_Icc_self ht) hx hC hκ (hd x hx)).trans
      (show _ ≤ W by unfold W; linarith)
  constructor
  · intro k hε
    refine ⟨fun t ht x hx => (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg he.le Metric.infDist_nonneg) (norm_nonneg _))).trans (hv t ht x hx),
      fun t ht x hx => (le_add_of_nonneg_left (mul_nonneg he.le (norm_nonneg _))).trans
        (hv t ht x hx),fun t ht => (hf t ht).1.trans hw₃,
      fun t ht => (hf t ht).2.trans (mul_le_mul_of_nonneg_right hw₃ he.le),
      multiplier B ε,multiplier_smooth B ε,
      fun t ht x hx => (hk ε he h₁ t ht x (subset_closure hx)).1.trans hw₂,?_⟩
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨fderiv ℝ (spinSignal B (ε^2) t),((spinSignal_regular B _).slice t).continuous_fderiv
      (by simp),?_⟩
    intro x hx
    exact ⟨((size_snd _ _).trans (h.sig _ t ht' x (subset_closure hx))).trans hw₁,
      (hk ε he h₁ t ht' x (subset_closure hx)).2.trans hw₂,
      (h.wall_error S hu he h₁ ht' hx hC hκ).trans
        (add_le_add (mul_le_mul_of_nonneg_right hw₄ (sq_nonneg _)) hε)⟩
  intro t ht hi x hx
  have hv' : trial S P ε t =ᶠ[𝓝 x] U t :=
    (eventually_mem_set.mpr (D.isOpen.mem_nhds hx)).mono fun _ hy =>
      trial_vanishes S P ht hi (subset_closure hy)
  rw [hv'.self_of_nhds,hv'.fderiv_eq]
  have hb := h.bg t ht x (subset_closure hx)
  exact ⟨((size_fst _ _).trans hb).trans hw₁,
    (mul_le_mul (hd x hx) ((size_snd _ _).trans hb) (norm_nonneg _) (abs_nonneg L)).trans
      (by unfold W;linarith)⟩

end
end NavierStokes.Stress.Rotation
