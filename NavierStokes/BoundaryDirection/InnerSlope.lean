module

public import NavierStokes.BoundaryDirection.InnerBound
public import NavierStokes.BoundaryDirection.WaveHeat
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ c H L : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {F G : SpaceTime d → Point d} {f : Profile}
    {I : Set ℝ} {s : T.Sample I} {V W : Point d} {p : ℝ × ℝ}


structure InnerSlope {D : Domain d} {T : D.TubeWidth} {I : Set ℝ}
    (s : T.Sample I) (F : SpaceTime d → Point d) (V : Point d) (H : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  slope : ‖V‖ ≤ H
  value : ‖F (s.t,s.x)‖ ≤ H
  normal : |⟪T.inward s.x,F (s.t,s.x)⟫| ≤ H*s.δ
  remainder : ∀ w, ‖fderiv ℝ (sectionAt F s.t) s.x w -
    (s.δ⁻¹ * ⟪T.inward s.x,w⟫) • V‖ ≤ H*‖w‖

namespace InnerSlope

theorem zero (s : T.Sample I) : InnerSlope s 0 0 0 := by
  refine ⟨contDiff_const,by simp,by simp,by simp,?_⟩
  intro w
  change ‖fderiv ℝ (fun _ => (0:Point d)) s.x w - _‖ ≤ _
  simp

theorem mono (h : InnerSlope s F V H) (hl : H ≤ L) : InnerSlope s F V L :=
  ⟨h.smooth,h.slope.trans hl,h.value.trans hl,
    h.normal.trans (mul_le_mul_of_nonneg_right hl s.pos.le),
    fun w => (h.remainder w).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

theorem add (h : InnerSlope s F V H) (g : InnerSlope s G W L) :
    InnerSlope s (F+G) (V+W) (H+L) := by
  refine ⟨h.smooth.add g.smooth,(norm_add_le _ _).trans (add_le_add h.slope g.slope),
    (norm_add_le _ _).trans (add_le_add h.value g.value),?_,?_⟩
  · rw [Pi.add_apply,inner_add_right,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h.normal g.normal)
  intro w
  change ‖fderiv ℝ (sectionAt F s.t + sectionAt G s.t) s.x w - _‖ ≤ _
  rw [fderiv_add ((section_smooth h.smooth _).differentiable (by simp) _)
    ((section_smooth g.smooth _).differentiable (by simp) _),add_apply,smul_add,
    add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.remainder w) (g.remainder w))

theorem scale (h : InnerSlope s F V H) {r : ℝ} (hr : 0 ≤ r) :
    InnerSlope s (r • F) (r • V) (r*H) := by
  refine ⟨h.smooth.const_smul r,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left h.slope hr
  · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left h.value hr
  · rw [Pi.smul_apply,real_inner_smul_right,abs_mul,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.normal hr
  intro w
  change ‖fderiv ℝ (r • sectionAt F s.t) s.x w - _‖ ≤ _
  rw [fderiv_const_smul ((section_smooth h.smooth _).differentiable (by simp) _),
    smul_apply,smul_comm _ r,← smul_sub,norm_smul,Real.norm_of_nonneg hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.remainder w) hr

theorem grad (h : InnerSlope s F V H) (w : Point d) :
    ‖fderiv ℝ (sectionAt F s.t) s.x w‖ ≤ 2*H*s.δ⁻¹*‖w‖ := by
  have h₀ := (norm_nonneg _).trans h.slope
  apply (norm_le_norm_sub_add _ ((s.δ⁻¹ * ⟪T.inward s.x,w⟫) • V)).trans
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
  have he : ‖⟪T.inward s.x,w⟫‖ ≤ ‖T.inward s.x‖*‖w‖ := norm_inner_le_norm _ _
  rw [T.inward_norm s.tube,one_mul] at he
  apply (add_le_add (h.remainder w) (mul_le_mul
    (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr s.pos.le)) h.slope
    (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr s.pos.le) (norm_nonneg _)))).trans
  have hm := le_mul_of_one_le_right (mul_nonneg h₀ (norm_nonneg w)) ((one_le_inv₀ s.pos).mpr s.small)
  linarith

theorem reset (h : InnerSlope s F V H) : InnerSlope s F 0 (2*H*s.δ⁻¹) := by
  have h₀ := (norm_nonneg _).trans h.slope
  have hm : H ≤ 2*H*s.δ⁻¹ := (show H ≤ 2*H by linarith).trans
    (le_mul_of_one_le_right (by positivity) ((one_le_inv₀ s.pos).mpr s.small))
  refine ⟨h.smooth,by rw [norm_zero];exact h₀.trans hm,(h.mono hm).value,(h.mono hm).normal,?_⟩
  intro w
  rw [smul_zero,sub_zero]
  exact h.grad w

theorem sum {Y : ι → SpaceTime d → Point d} {Z : ι → Point d}
    (h : ∀ i, InnerSlope s (Y i) (Z i) H) :
    InnerSlope s (∑ i, Y i) (∑ i, Z i) (Fintype.card ι * H) := by
  classical
  rw [← show ∑ _i : ι, H = Fintype.card ι * H by simp]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | @insert i a hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
      exact (h i).add ih

end InnerSlope

end NavierStokes.BoundaryDirection
