module

public import NavierStokes.Stress.OscSize
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {ι : Type} [Fintype ι] {a b δ C κ : ℝ} {W : ι → Wave D (Ioo a b) Q j}
    {U : Field d} {n : ι → ℕ} {P : Projections W U}

theorem size_fst (A : Point d → Point d) (x : Point d) : ‖A x‖ ≤ size A x :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem size_snd (A : Point d → Point d) (x : Point d) : ‖fderiv ℝ A x‖ ≤ size A x :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem size_action {A : Point d → Point d} {x v : Point d} {M N : ℝ}
    (ha : size A x ≤ M) (hv : ‖v‖ ≤ N) : ‖fderiv ℝ A x v‖ ≤ M*N :=
  ((fderiv ℝ A x).le_opNorm v).trans
    (mul_le_mul ((size_snd _ _).trans ha) hv (norm_nonneg _) ((size_nonneg _ _).trans ha))

theorem repair_closed (S : Response n P δ C κ) {t : ℝ} (ht : t ∈ Icc a b)
    {x : Point d} (hx : x ∈ closure D.carrier) : size (S.R t) x ≤ C*δ := by
  have hm : Continuous (fun y => size (S.R t) y) :=
    (size_joint (U := S.R) S.repair).comp (f := fun y : Point d => (t,y)) (continuous_const.prodMk continuous_id)
  exact closure_minimal (t := {y | size (S.R t) y ≤ C * δ}) (fun y hy => S.small t ht y hy)
    (isClosed_le hm continuous_const) hx

structure Budget (n : ι → ℕ) (P : Projections W U) (C M : ℝ) : Prop where
  nonneg : 0 ≤ M
  base : ∀ δ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, size ((U+signal n W δ) t) x ≤ M
  small : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
    size (fast (corrector n P) δ t) x + C*δ ≤ M*δ
  slow : ∀ θ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, ‖slowHeat D (corrector n P) t θ x‖ ≤ M

theorem budget (n : ι → ℕ) (P : Projections W U) (h : Regular U) (C : ℝ) :
    ∃ M, Budget n P C M := by
  obtain ⟨A,_,ha⟩ := size_bound D a b h
  obtain ⟨B,_,hb⟩ := signal_size n W a b
  obtain ⟨E,_,he⟩ := fast_size D (corrector n P) a b
  obtain ⟨F,hF,hf⟩ := slow_size D (corrector n P) a b
  let M := max (max (A+B) (E+C)) F
  have hm : F ≤ M := le_max_right _ _
  refine ⟨M,hF.trans hm,?_,?_,fun θ t ht x hx => (hf θ t ht x hx).trans hm⟩
  · intro δ t ht x hx
    exact (size_add (h.slice t) ((signal_regular n W δ).slice t) x).trans
      ((add_le_add (ha t ht x hx) (hb δ t ht x hx)).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
  intro δ hδ h₁ t ht x hx
  apply (add_le_add_left (he δ hδ h₁ t ht x hx) (C*δ)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hδ.le

variable {M : ℝ} (hm : Budget n P C M) (S : Response n P δ C κ)
  (hu : Regular U) (hδ : 0 < δ) (h₁ : δ ≤ 1) {t : ℝ} (ht : t ∈ Icc a b)
  {x : Point d} (hx : x ∈ closure D.carrier)

include hδ h₁ ht hx in
theorem Budget.offset (hm : Budget n P C M) :
    size (Osc.offset S t) x ≤ M * δ := by
  apply (size_add (Regular.slice S.repair t) ((fast_smooth _ _).slice t) x).trans
  rw [add_comm]
  exact (add_le_add_right (repair_closed S ht hx) _).trans (hm.small δ hδ h₁ t ht x hx)

include hm hu hδ h₁ ht hx in
theorem Budget.outer_size : size (outer S t) x ≤ M+M := by
  apply (size_add ((regular_add hu (signal_regular n W δ)).slice t)
    ((offset_regular S).slice t) x).trans
  exact add_le_add (hm.base δ t ht x hx)
    ((hm.offset S hδ h₁ ht hx).trans (mul_le_of_le_one_right hm.nonneg h₁))

include hm hδ h₁ ht in
theorem Budget.outer_normal (hz : EqOn (U t) 0 (frontier D.carrier))
    {y : Point d} (hy : y ∈ frontier D.carrier) :
    |⟪D.normal y,outer S t y⟫| ≤ (M+M)*δ := by
  simp only [outer,Pi.add_apply]
  rw [show U t y = 0 from hz hy,zero_add,
    inner_add_right,signal_tangent n W δ t hy,zero_add]
  apply (abs_real_inner_le_norm _ _).trans
  rw [D.normal_unit hy,one_mul]
  exact ((size_fst _ _).trans (hm.offset S hδ h₁ ht (frontier_subset_closure hy))).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm.nonneg) hδ.le)

include hm hu hδ h₁ ht hx in
theorem Budget.outer_transport :
    ‖transport (outer S) t x - transport (U+signal n W δ) t x‖ ≤ (3*M*M)*δ := by
  have ha := regular_add hu (signal_regular n W δ)
  have hb := offset_regular S
  have hA := hm.base δ t ht x hx
  have hB := hm.offset S hδ h₁ ht hx
  have hB' := hB.trans (mul_le_of_le_one_right hm.nonneg h₁)
  rw [outer,transport_add ha hb,add_assoc,add_sub_cancel_left,mixed]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add (size_action hA ((size_fst _ _).trans hB))
      (size_action hB ((size_fst _ _).trans hA))))
    (size_action hB ((size_fst _ _).trans hB'))).trans
  exact le_of_eq (by ring)

include hm hu hδ h₁ ht hx in
theorem Budget.outer_bound : ‖outerError S t x‖ ≤ (M+3*M*M)*δ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos hδ),add_mul]
  apply add_le_add _ (hm.outer_transport S hu hδ h₁ ht hx)
  rw [mul_comm M δ]
  exact mul_le_mul (show δ^2 ≤ δ by rw [sq];exact mul_le_of_le_one_right hδ.le h₁)
    (hm.slow _ t ht x hx) (norm_nonneg _) hδ.le

end
end NavierStokes.Stress.Osc
