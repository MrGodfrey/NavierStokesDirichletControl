module

public import NavierStokes.Layers.CollarCoordinates
import Mathlib.Tactic.Linarith

/-! # The Euclidean gradient of the signed depth is the inward unit normal -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {z : Point d}

/-- Inward normal, extended constantly on normal segments. -/
def inward (z : Point d) := -D.normalExtension (T.foot z)

theorem inward_smooth (hz : z ∈ T.tube) : ContDiffAt ℝ ∞ T.inward z :=
  (D.normalExtension_smooth.contDiffAt.comp z (T.foot_smooth hz)).neg

theorem inward_eq (hz : z ∈ T.tube) : T.inward z = -D.normal (T.foot z) := by
  rw [inward,D.normalExtension_eq (T.foot_mem hz)]

theorem inward_wall (hz : z ∈ frontier D.carrier) : T.inward z = -D.normal z := by
  rw [T.inward_eq (T.wall_subset hz),T.foot_wall hz]

theorem inward_norm (hz : z ∈ T.tube) : ‖T.inward z‖ = 1 := by
  rw [T.inward_eq hz,norm_neg,D.normal_unit (T.foot_mem hz)]

theorem inward_self (hz : z ∈ T.tube) : ⟪T.inward z,T.inward z⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,T.inward_norm hz,one_pow]

theorem reconstruct (hz : z ∈ T.tube) : T.foot z + T.depth z • T.inward z = z := by
  rw [inward,smul_neg,← sub_eq_add_neg]
  exact T.tubePoint_coords hz

theorem foot_tangent (hz : z ∈ T.tube) (v : Point d) :
    ⟪T.inward z,fderiv ℝ T.foot z v⟫ = 0 := by
  obtain ⟨C⟩ := flatChart_exists (T.foot_mem hz)
  let a := innerSL ℝ (D.normal (T.foot z))
  have he : (a ∘ C.e ∘ T.foot) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [T.isOpen_tube.eventually_mem hz,
      (T.foot_smooth hz).continuousAt.eventually (C.e.open_source.eventually_mem C.center)]
      with y hy hc
    exact (C.wall _ hc).mp (T.foot_mem hy)
  have h := a.hasFDerivAt.comp z (C.derivative.comp z
    ((T.foot_smooth hz).differentiableAt (by simp)).hasFDerivAt)
  have hi := DFunLike.congr_fun (h.fderiv.symm.trans he.fderiv_eq) v
  rw [fderiv_fun_const,Pi.zero_apply,zero_apply] at hi
  rw [T.inward_eq hz,inner_neg_left,neg_eq_zero]
  exact hi

theorem inward_tangent (hz : z ∈ T.tube) (v : Point d) :
    ⟪T.inward z,fderiv ℝ T.inward z v⟫ = 0 := by
  have he : (fun w => ⟪T.inward w,T.inward w⟫) =ᶠ[𝓝 z] fun _ => (1:ℝ) :=
    (T.isOpen_tube.eventually_mem hz).mono fun _ h => T.inward_self h
  have hd := (T.inward_smooth hz).differentiableAt (by simp)
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_inner_apply ℝ hd hd,fderiv_fun_const,Pi.zero_apply,zero_apply,real_inner_comm (T.inward z)] at h
  linarith

theorem derivative_reconstruct (hz : z ∈ T.tube) (v : Point d) :
    fderiv ℝ T.foot z v + (T.depth z • fderiv ℝ T.inward z v +
      fderiv ℝ T.depth z v • T.inward z) = v := by
  have he : (fun w => T.foot w + T.depth w • T.inward w) =ᶠ[𝓝 z] id :=
    (T.isOpen_tube.eventually_mem hz).mono fun _ h => T.reconstruct h
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  have hf := (T.foot_smooth hz).differentiableAt (by simp)
  have hw := (T.inward_smooth hz).differentiableAt (by simp)
  have hr := (T.depth_smooth hz).differentiableAt (by simp)
  rw [fderiv_fun_add hf (show DifferentiableAt ℝ (fun w => T.depth w • T.inward w) z from hr.smul hw),fderiv_fun_smul hr hw,fderiv_id] at h
  exact h

theorem depth_deriv (hz : z ∈ T.tube) (v : Point d) :
    fderiv ℝ T.depth z v = ⟪T.inward z,v⟫ := by
  have h := congrArg (inner ℝ (T.inward z)) (T.derivative_reconstruct hz v)
  rwa [inner_add_right,inner_add_right,T.foot_tangent hz,real_inner_smul_right,
    T.inward_tangent hz,real_inner_smul_right,T.inward_self hz,
    mul_zero,zero_add,zero_add,mul_one] at h

theorem depth_gradient (hz : z ∈ T.tube) : gradient T.depth z = T.inward z := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,T.depth_deriv hz]

theorem foot_deriv (hz : z ∈ T.tube) (v : Point d) :
    fderiv ℝ T.foot z v =
      wallProjection (T.inward z) v - T.depth z • fderiv ℝ T.inward z v := by
  have h := T.derivative_reconstruct hz v
  rw [T.depth_deriv hz,← add_assoc] at h
  exact eq_sub_of_add_eq (eq_sub_of_add_eq h)

theorem foot_deriv_wall (hz : z ∈ frontier D.carrier) (v : Point d) :
    fderiv ℝ T.foot z v = wallProjection (D.normal z) v := by
  rw [T.foot_deriv (T.wall_subset hz),T.depth_wall hz,zero_smul,sub_zero,T.inward_wall hz]
  simp only [wallProjection_apply,inner_neg_left,neg_smul,smul_neg,neg_neg]

end NavierStokes.Domain.TubeWidth
