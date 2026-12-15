module

public import NavierStokes.Stress.OscBudget
public import NavierStokes.Remainder.HardyGeometry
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

theorem envelope_bound (D : Domain d) (hκ : 0 < κ) (hδ : 0 < δ) (x : Point d) :
    envelope D κ δ x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) Metric.infDist_nonneg) hδ.le)

theorem envelope_positive (D : Domain d) (κ δ : ℝ) (x : Point d) :
    0 < envelope D κ δ x := Real.exp_pos _

variable {M : ℝ} (hm : Budget n P C M) (S : Response n P δ C κ)
    (hu : Regular U) (hδ : 0 < δ) (h₁ : δ ≤ 1) {t : ℝ} (ht : t ∈ Icc a b)
    {x : Point d} (hx : x ∈ D.carrier)

include S hδ ht hx in
theorem layer_bound :
    ‖S.L t x‖ + D.wallDist x * ‖fderiv ℝ (S.L t) x‖ ≤ C * envelope D κ δ x := by
  apply le_trans _ (S.size t ht x hx)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hδ.le) (norm_nonneg _)) _

include S hδ ht hx in
theorem layer_value : ‖S.L t x‖ ≤ C * envelope D κ δ x :=
  (le_add_of_nonneg_right (mul_nonneg Metric.infDist_nonneg (norm_nonneg _))).trans
    (layer_bound S hδ ht hx)

include hm S hu hδ h₁ ht hx in
theorem Budget.collar_bound (hz : EqOn (U t) 0 (frontier D.carrier)) :
    ‖collarError S t x‖ ≤ (C + (M+M)*C + C*(1+(M+M))) * envelope D κ δ x := by
  have hY {y : Point d} (hy : y ∈ closure D.carrier) := hm.outer_size S hu hδ h₁ ht hy
  have h₀ := S.linear _ ht _ hx
  have hs := size_action (hY (subset_closure hx)) (layer_value S hδ ht hx)
  have he := S.transport _ ht _ (add_nonneg hm.nonneg hm.nonneg) _ ((outer_regular S hu).slice t)
    (fun _ hy => hY hy) (fun _ hy => hm.outer_normal S hδ h₁ ht hz hy) _ hx
  rw [add_mul,add_mul C,mul_assoc (M+M) C]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ hs)) he)

include hm S hu hδ h₁ ht hx in
theorem Budget.weighted (hC : 0 < C) (hκ : 0 < κ) {B : ℝ} (hb : D.wallDist x ≤ B) :
    ‖approx S t x‖ + D.wallDist x * ‖fderiv ℝ (approx S t) x‖ ≤
      (M+M) + B*(M+M) + C := by
  have hY := hm.outer_size S hu hδ h₁ ht (subset_closure hx)
  have hV := ((layer_bound S hδ ht hx).trans
    (mul_le_of_le_one_right hC.le (envelope_bound D hκ hδ x)))
  rw [approx,Pi.add_apply,Pi.add_apply,fderiv_add
    (((outer_regular S hu).slice t).differentiable (by simp) x)
    ((Regular.slice S.layer t).differentiable (by simp) x)]
  have h₀ : 0 ≤ D.wallDist x := Metric.infDist_nonneg
  apply (add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀)).trans
  rw [mul_add,add_add_add_comm]
  exact add_le_add (add_le_add ((size_fst _ _).trans hY)
    (mul_le_mul hb ((size_snd _ _).trans hY) (norm_nonneg _) (h₀.trans hb))) hV

end
end NavierStokes.Stress.Osc
