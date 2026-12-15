module

public import NavierStokes.Layers.CollarLayer

/-! # First derivatives of the collar transformation on the wall -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {y : Point d}

def frame (x : Point d) := T.matrix (T.depth x) (T.foot x)

theorem frame_wall (hy : y ∈ frontier D.carrier) :
    T.frame y = ContinuousLinearMap.id ℝ _ := by rw [frame,T.depth_wall hy,T.matrix_zero]

theorem frame_deriv (hy : y ∈ frontier D.carrier) :
    HasFDerivAt T.frame ((fderiv ℝ T.depth y).smulRight (fderiv ℝ T.inward y)) y := by
  have hx := T.wall_subset hy
  have hf := (T.foot_smooth hx).differentiableAt (by simp)
  have ht := (T.depth_smooth hx).differentiableAt (by simp)
  have hn : DifferentiableAt ℝ (fderiv ℝ T.inward) (T.foot y) := by
    rw [T.foot_wall hy]
    exact ((T.inward_smooth hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := (ht.hasFDerivAt.smul (hn.hasFDerivAt.comp y hf.hasFDerivAt)).const_add
    (ContinuousLinearMap.id ℝ (Point d))
  rw [T.depth_wall hy,zero_smul ℝ _,zero_add,Function.comp_apply,T.foot_wall hy] at h
  exact h

theorem frame_jac_deriv (hy : y ∈ frontier D.carrier) :
    HasFDerivAt (fun z => (T.frame z).det)
      (Piola.tr (fderiv ℝ T.inward y) • fderiv ℝ T.depth y) y := by
  have h := (smooth_det.differentiable (by simp) (T.frame y)).hasFDerivAt.comp y
    (T.frame_deriv hy)
  have he : fderiv ℝ (fun L : Piola.End d => L.det) (T.frame y) ∘L
      (fderiv ℝ T.depth y).smulRight (fderiv ℝ T.inward y) =
      Piola.tr (fderiv ℝ T.inward y) • fderiv ℝ T.depth y := by
    apply ContinuousLinearMap.ext
    intro v
    rw [T.frame_wall hy,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      map_smul,Piola.jacobi _ _ (ContinuousLinearMap.id ℝ _) rfl,Piola.det_id,one_mul,
      smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  rw [he] at h
  exact h

theorem div_layer_at {W : ℝ → Point d → Point d} {r : ℝ}
    (hy : y ∈ frontier D.carrier) (hw : ContDiffAt ℝ ∞ W.uncurry (r,y)) :
    Piola.div (T.layer W r) y + Piola.div T.inward y * ⟪T.inward y,W r y⟫ =
      Piola.div (T.sample W r) y := by
  have hx := T.wall_subset hy
  have hh : ContDiffAt ℝ ∞ W.uncurry (r + T.depth y,T.foot y) := by
    rwa [T.depth_wall hy,add_zero,T.foot_wall hy]
  have hl := (T.layer_smooth hx hh).differentiableAt (by simp)
  have hs := (T.sample_smooth hx hh).differentiableAt (by simp)
  have he : (fun z => (T.frame z).det • T.layer W r z) =ᶠ[𝓝 y]
      fun z => T.frame z (T.sample W r z) :=
    (T.isOpen_tube.eventually_mem hx).mono fun _ hz => T.layer_balance W r hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hm := T.frame_deriv hy
  have hj := T.frame_jac_deriv hy
  have hflip : ((fderiv ℝ T.depth y).smulRight (fderiv ℝ T.inward y)).flip (W r y) =
      (fderiv ℝ T.depth y).smulRight (fderiv ℝ T.inward y (W r y)) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [fderiv_fun_smul hj.differentiableAt hl,fderiv_clm_apply hm.differentiableAt hs,
    hj.fderiv,hm.fderiv,T.frame_wall hy,Piola.det_id,one_smul,
    T.layer_wall _ _ hy,T.sample_wall _ _ hy,hflip] at hd
  have ht := congrArg Piola.tr hd
  rw [map_add,map_add,Piola.tr_smulRight,Piola.tr_smulRight,smul_apply,
    smul_eq_mul,T.depth_deriv hx,T.depth_deriv hx,T.inward_tangent hx,add_zero] at ht
  exact ht

end NavierStokes.Domain.TubeWidth
