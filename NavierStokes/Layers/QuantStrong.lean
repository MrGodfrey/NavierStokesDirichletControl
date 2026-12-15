module

public import NavierStokes.Layers.QuantRunning
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


theorem moving_strong_bound {f : Profile} (hf : Cell f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      0 ≤ B → OnClosure D 3 A.uncurry B →
      ∀ δ ∈ Ioc (0:ℝ) 1, ∀ t, ∀ x ∈ D.carrier,
        JetBound 2 (T.moving A f δ t) x (C*B*δ⁻¹^2) ∧
        ‖deriv (fun r => T.moving A f δ r x) t‖ ≤ C*B*δ⁻¹^2 := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds 2
  obtain ⟨U,hU,h₁⟩ := T.running_strong_bound hf
  obtain ⟨V,hV,h₂⟩ := T.running_strong_bound hf.radialTail_spec.1
  refine ⟨(U+V)*C,by positivity,?_⟩
  intro A B ha hB hb δ hδ t x hx
  let u := fun t => T.mainWeight (A t)
  let v := fun t => T.tailWeight (A t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family ha
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family ha
  have uz (t) : ∀ x ∉ T.core, u t x = 0 := fun _ hx => T.extend_zero (T.mainJet_capped _) hx
  have vz (t) : ∀ x ∉ T.core, v t x = 0 := fun _ hx => T.extend_zero (T.tailJet_capped _) hx
  have hr := T.running_smooth hu uz hf δ
  have hs := T.running_smooth hv vz hf.radialTail_spec.1 δ
  obtain ⟨hm,hn,_⟩ := h ha hB hb
  obtain ⟨h₃,h₄⟩ := h₁ hu (mul_nonneg hC hB) hm uz δ hδ t x hx
  obtain ⟨h₅,h₆⟩ := h₂ hv (mul_nonneg hC hB) hn vz δ hδ t x hx
  have he : (U+V)*C*B*δ⁻¹^2 = U*(C*B)*δ⁻¹^2 + V*(C*B)*δ⁻¹^2 := by ring
  rw [he]
  constructor
  · have hd : JetBound 2 (δ • T.running δ v (radialTail f) t) x (V*(C*B)*δ⁻¹^2) := by
      intro j hj
      rw [iteratedFDeriv_const_smul_apply ((flow_slice hs t).contDiffAt.of_le (by simp)),
        norm_smul,Real.norm_of_nonneg hδ.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans (h₅ j hj)
    exact h₃.add hd (flow_slice hr t).contDiffAt
      ((flow_slice hs t).const_smul δ).contDiffAt
  · have ht {W : Flow d} (hw : ContDiff ℝ ∞ W.uncurry) :
        DifferentiableAt ℝ (fun r => W r x) t :=
      (hw.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) _
    have hd := ((ht hr).hasDerivAt.add ((ht hs).hasDerivAt.const_smul δ)).deriv
    apply le_trans (le_of_eq (congrArg norm hd))
    apply (norm_add_le _ _).trans
    apply add_le_add h₄
    rw [norm_smul,Real.norm_of_nonneg hδ.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans h₆

end NavierStokes.Domain.TubeWidth
