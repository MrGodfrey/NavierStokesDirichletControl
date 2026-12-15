module

public import NavierStokes.Layers.CollarPiola
public import NavierStokes.Layers.CollarSide

/-! # Translation along normals, with its differential and Jacobian -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x y : Point d} {r : ℝ}

def shift (r : ℝ) (x : Point d) := x + r • T.inward x

def matrix (r : ℝ) (x : Point d) : Piola.End d :=
  ContinuousLinearMap.id ℝ _ + r • fderiv ℝ T.inward x

def jac (r : ℝ) (x : Point d) := (T.matrix r x).det

theorem shift_wall (r : ℝ) (hy : y ∈ frontier D.carrier) :
    T.shift r y = D.tubePoint r y := by
  simp [shift,tubePoint,T.inward_wall hy,D.normalExtension_eq hy,sub_eq_add_neg]

theorem shift_eq (r : ℝ) (hx : x ∈ T.tube) :
    T.shift r x = D.tubePoint (r + T.depth x) (T.foot x) := by
  rw [← T.shift_wall _ (T.foot_mem hx),shift,shift,
    show T.inward (T.foot x) = T.inward x by unfold inward; rw [T.foot_wall (T.foot_mem hx)],
    add_comm r,add_smul,← add_assoc,T.reconstruct hx]

theorem shift_mem (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.shift r x ∈ T.tube := by
  rw [T.shift_eq r hx]
  exact T.tubePoint_mem hr (T.foot_mem hx)

theorem depth_shift (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.depth (T.shift r x) = r + T.depth x := by
  rw [T.shift_eq r hx,T.depth_tubePoint hr (T.foot_mem hx)]

theorem foot_shift (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.foot (T.shift r x) = T.foot x := by
  rw [T.shift_eq r hx,T.foot_tubePoint hr (T.foot_mem hx)]

theorem inward_shift (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.inward (T.shift r x) = T.inward x := by
  unfold inward
  rw [T.foot_shift hx hr]

theorem shift_add (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) (s : ℝ) :
    T.shift s (T.shift r x) = T.shift (s + r) x := by
  rw [shift,T.inward_shift hx hr,shift,shift,add_comm s r,add_smul,add_assoc]

theorem shift_eventually (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    ∀ᶠ z in 𝓝 x, z ∈ T.tube ∧ |r + T.depth z| < T.radius :=
  (T.isOpen_tube.eventually_mem hx).and
    (((T.depth_smooth hx).continuousAt.const_add r).abs.eventually (gt_mem_nhds hr))

theorem shift_smooth (r : ℝ) (hx : x ∈ T.tube) : ContDiffAt ℝ ∞ (T.shift r) x :=
  contDiffAt_id.add ((contDiffAt_const (c := r)).smul (T.inward_smooth hx))

theorem shift_deriv (r : ℝ) (hx : x ∈ T.tube) :
    fderiv ℝ (T.shift r) x = T.matrix r x := by
  unfold shift matrix
  have hd := (T.inward_smooth hx).differentiableAt (by simp)
  exact (hasFDerivAt_id x |>.add (hd.hasFDerivAt.const_smul r)).fderiv

theorem matrix_add (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) (s : ℝ) :
    T.matrix s (T.shift r x) ∘L T.matrix r x = T.matrix (s + r) x := by
  have he : T.shift s ∘ T.shift r =ᶠ[𝓝 x] T.shift (s+r) :=
    (T.shift_eventually hx hr).mono fun _ h => T.shift_add h.1 h.2 s
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((T.shift_smooth s (T.shift_mem hx hr)).differentiableAt (by simp))
    ((T.shift_smooth r hx).differentiableAt (by simp)),T.shift_deriv _ (T.shift_mem hx hr),
    T.shift_deriv _ hx,T.shift_deriv _ hx] at h
  exact h

theorem jac_add (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) (s : ℝ) :
    T.jac s (T.shift r x) * T.jac r x = T.jac (s + r) x := by
  unfold jac
  rw [← Piola.det_comp,T.matrix_add hx hr]

@[simp] theorem shift_zero (x : Point d) : T.shift 0 x = x := by simp [shift]

@[simp] theorem matrix_zero (x : Point d) :
    T.matrix 0 x = ContinuousLinearMap.id ℝ _ := by
  unfold matrix
  rw [zero_smul ℝ (fderiv ℝ T.inward x),add_zero]

@[simp] theorem jac_zero (x : Point d) : T.jac 0 x = 1 := by
  rw [jac,T.matrix_zero,Piola.det_id]

theorem matrix_inv_left (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.matrix (-r) (T.shift r x) ∘L T.matrix r x = ContinuousLinearMap.id ℝ _ := by
  rw [T.matrix_add hx hr,neg_add_cancel,T.matrix_zero]

theorem matrix_inv_right (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.matrix r x ∘L T.matrix (-r) (T.shift r x) = ContinuousLinearMap.id ℝ _ := by
  have hh : |-r + T.depth (T.shift r x)| < T.radius := by
    rw [T.depth_shift hx hr,neg_add_cancel_left]
    exact T.depth_lt hx
  have h := T.matrix_inv_left (T.shift_mem hx hr) hh
  rwa [neg_neg,T.shift_add hx hr,neg_add_cancel,T.shift_zero] at h

theorem jac_ne (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    T.jac r x ≠ 0 := by
  have h := T.jac_add hx hr (-r)
  rw [neg_add_cancel,T.jac_zero] at h
  exact right_ne_zero_of_mul_eq_one h

end NavierStokes.Domain.TubeWidth
