module

public import NavierStokes.Layers.SmallRunning
import Mathlib.Tactic.Linarith

/-! # Normal variation and the weighted spatial derivative -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {I : Set ℝ}
  {L : Family d}

namespace Sample

variable (s : T.Sample I)

theorem half : T.depth s.x ≤ T.radius / 2 := by
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,he⟩ := s.core
  change D.tubePoint r y = s.x at he
  rw [← he,T.depth_tubePoint ((abs_le.mpr hr).trans_lt (half_lt_self T.pos)) hy]
  exact hr.2

theorem segment {r : ℝ} (hr : r ∈ Icc 0 (T.depth s.x)) :
    D.tubePoint r (T.foot s.x) ∈ T.core ∩ closure D.carrier := by
  have hh : |r| ≤ T.radius / 2 := by rw [abs_of_nonneg hr.1]; exact hr.2.trans s.half
  have hy := T.foot_mem s.tube
  refine ⟨⟨(r,T.foot s.x),⟨abs_le.mp hh,hy⟩,rfl⟩,?_⟩
  rcases hr.1.eq_or_lt with he|he
  · rw [← he,D.tubePoint_zero]
    exact frontier_subset_closure hy
  exact subset_closure ((T.tubePoint_inside (hh.trans_lt (half_lt_self T.pos)) hy).mpr he)

theorem travel {Y : Point d → Point d} {C : ℝ}
    (hs : ∀ x ∈ T.core, DifferentiableAt ℝ Y x)
    (hb : ∀ x ∈ T.core ∩ closure D.carrier, ‖fderiv ℝ Y x‖ ≤ C) :
    ‖Y s.x - Y (T.foot s.x)‖ ≤ C * T.depth s.x := by
  let g := fun r => D.tubePoint r (T.foot s.x)
  have hg (r) : HasDerivAt g (T.inward s.x) r := D.tubePoint_deriv _ _
  have hd r (hr : r ∈ Icc 0 (T.depth s.x)) :
      HasDerivAt (Y ∘ g) (fderiv ℝ Y (g r) (T.inward s.x)) r :=
    (hs _ (s.segment hr).1).hasFDerivAt.comp_hasDerivAt r (hg r)
  have hh r (hr : r ∈ Icc 0 (T.depth s.x)) : ‖deriv (Y ∘ g) r‖ ≤ C := by
    rw [(hd _ hr).deriv]
    exact ((fderiv ℝ Y (g r)).le_opNorm _).trans
      (by rw [T.inward_norm s.tube,mul_one]; exact hb _ (s.segment hr))
  have h := (convex_Icc (0:ℝ) (T.depth s.x)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hr => (hd _ hr).differentiableAt) hh (left_mem_Icc.mpr s.depth_pos.le)
      (right_mem_Icc.mpr s.depth_pos.le)
  simpa only [Function.comp_apply,g,T.tubePoint_coords s.tube,D.tubePoint_zero,
    sub_zero,Real.norm_of_nonneg s.depth_pos.le] using h

theorem normal_bound {Y : Point d → Point d} {M : ℝ}
    (hY : ContDiff ℝ ∞ Y)
    (hb : ∀ x ∈ closure D.carrier, ‖Y x‖ + ‖fderiv ℝ Y x‖ ≤ M)
    (hn : ∀ x ∈ frontier D.carrier, |⟪D.normal x,Y x⟫| ≤ M * s.δ) :
    ‖s.δ⁻¹ * ⟪T.inward s.x,Y s.x⟫‖ ≤ M * (1 + s.z) := by
  have h := s.travel (Y := Y) (C := M) (fun x _ => hY.differentiable (by simp) x)
    (fun x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x hx.2))
  have h₁ := norm_inner_le_norm (𝕜 := ℝ) (T.inward s.x) (Y s.x - Y (T.foot s.x))
  rw [T.inward_norm s.tube,one_mul,inner_sub_right] at h₁
  have h₂ : ‖⟪T.inward s.x,Y (T.foot s.x)⟫‖ ≤ M * s.δ := by
    rw [T.inward_eq s.tube,inner_neg_left,norm_neg,Real.norm_eq_abs]
    exact hn _ (T.foot_mem s.tube)
  have he := (norm_le_norm_sub_add ⟪T.inward s.x,Y s.x⟫ ⟪T.inward s.x,Y (T.foot s.x)⟫).trans
    (add_le_add (h₁.trans h) h₂)
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le),inv_mul_le_iff₀ s.pos]
  rw [s.depth_eq] at he
  exact he.trans (le_of_eq (by ring))

end Sample

theorem Ordered.scaled_gradient (h : T.Ordered I L) :
    Decays (fun s : T.Sample I => s.δ • fderiv ℝ (L s.δ s.t) s.x) := by
  obtain ⟨u,v,hu,hv,he⟩ := h.deriv
  have hu' := hu.delta
  have hu'' : Decays (fun s => ‖s.δ • u s‖) := hu'.of_le fun _ => (norm_norm _).le
  have hv' : Decays (fun s => ‖v s‖) := hv.of_le fun _ => (norm_norm _).le
  apply (hu''.add hv').of_le
  intro s
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  rw [smul_apply,he,smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ s.pos.ne',one_mul,add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((s.δ • u s).le_opNorm z) ?_
  rw [norm_smul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (by rw [T.inward_norm s.tube,one_mul])

theorem Ordered.size (h : T.Ordered I L) :
    Decays (fun s : T.Sample I => ‖L s.δ s.t s.x‖ +
      (Metric.infDist s.x (frontier D.carrier) + s.δ) * ‖fderiv ℝ (L s.δ s.t) s.x‖) := by
  have hn {E : Type} [NormedAddCommGroup E] {F : T.Sample I → E}
      (h : Decays F) : Decays (fun s => ‖F s‖) := h.of_le fun _ => (norm_norm _).le
  have hd := h.scaled_gradient
  apply ((hn h.value).add ((hn hd.weight).add (hn hd))).of_le
  intro s
  rw [Real.norm_of_nonneg (by have := s.pos; have : 0 ≤ Metric.infDist s.x (frontier D.carrier) := Metric.infDist_nonneg; positivity),
    Real.norm_of_nonneg (by positivity),norm_smul,norm_smul,Real.norm_of_nonneg s.zpos.le,
    Real.norm_of_nonneg s.pos.le,add_mul,← mul_assoc,mul_comm s.z,← s.depth_eq]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right
    (T.infDist_le_depth s.tube s.inside) (norm_nonneg _)) le_rfl)

end NavierStokes.Domain.TubeWidth
