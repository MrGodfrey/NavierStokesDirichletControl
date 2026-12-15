module

public import NavierStokes.Layers.CollarFlow

/-! # The normal Jacobian is positive and fixes the normal direction -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x y : Point d} {r : ℝ}

theorem matrix_smooth (r : ℝ) (hx : x ∈ T.tube) :
    ContDiffAt ℝ ∞ T.matrix.uncurry (r,x) :=
  (contDiffAt_const (c := ContinuousLinearMap.id ℝ (Point d))).add
    (contDiffAt_fst.smul (((T.inward_smooth hx).fderiv_right (m := ∞) (by simp)).comp
      (r,x) contDiffAt_snd))

theorem jac_smooth (r : ℝ) (hx : x ∈ T.tube) : ContDiffAt ℝ ∞ T.jac.uncurry (r,x) :=
  smooth_det.contDiffAt.comp (r,x) (T.matrix_smooth r hx)

theorem jac_pos (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    0 < T.jac r x := by
  have h : Continuous (fun s => T.jac s x) := continuous_iff_continuousAt.mpr fun s =>
    (T.jac_smooth s hx).continuousAt.comp (f := fun a => (a,x))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  by_contra! hn
  have h0 : (0 : ℝ) ∈ uIcc (T.jac 0 x) (T.jac r x) :=
    mem_uIcc.mpr (.inr ⟨hn,by rw [T.jac_zero]; exact zero_le_one⟩)
  obtain ⟨s,hs,he⟩ := intermediate_value_uIcc (a := 0) (b := r) h.continuousOn h0
  apply T.jac_ne hx (r := s) _ he
  have h₁ := abs_lt.mp (T.depth_lt hx)
  have h₂ := abs_lt.mp hr
  rw [abs_lt]
  rcases mem_uIcc.mp hs with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith

theorem jac_wall_pos (hr : |r| < T.radius) (hy : y ∈ frontier D.carrier) :
    0 < T.jac r y := T.jac_pos (T.wall_subset hy) (by rwa [T.depth_wall hy,add_zero])

theorem inward_const (hx : x ∈ T.tube) : fderiv ℝ T.inward x (T.inward x) = 0 := by
  have hs : HasDerivAt (fun r => T.shift r x) (T.inward x) 0 := by
    simpa [shift] using (((hasDerivAt_id' (0:ℝ)).smul_const (T.inward x)).const_add x)
  have hd : DifferentiableAt ℝ T.inward (T.shift 0 x) := by
    rw [T.shift_zero]
    exact (T.inward_smooth hx).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp_hasDerivAt 0 hs
  have h0 : |0 + T.depth x| < T.radius := by simpa using T.depth_lt hx
  have he : (T.inward ∘ fun r => T.shift r x) =ᶠ[𝓝 (0:ℝ)] fun _ => T.inward x :=
    (((continuousAt_id.add_const (T.depth x)).abs.eventually (gt_mem_nhds h0))).mono
      fun _ h => T.inward_shift hx h
  have hu := ht.unique ((hasDerivAt_const (0:ℝ) (T.inward x)).congr_of_eventuallyEq he)
  rwa [T.shift_zero] at hu

theorem matrix_normal (r : ℝ) (hx : x ∈ T.tube) :
    T.matrix r x (T.inward x) = T.inward x := by
  simp [matrix,T.inward_const hx]

theorem matrix_tangent (r : ℝ) (hx : x ∈ T.tube) (v : Point d) :
    ⟪T.inward x,T.matrix r x v⟫ = ⟪T.inward x,v⟫ := by
  simp [matrix,inner_add_right,real_inner_smul_right,T.inward_tangent hx]

def piola (r : ℝ) (x : Point d) : Piola.End d := (T.jac r x)⁻¹ • T.matrix r x

@[simp] theorem piola_zero (x : Point d) : T.piola 0 x = ContinuousLinearMap.id ℝ _ := by
  simp [piola]

theorem piola_smooth (hx : x ∈ T.tube) (hr : |r + T.depth x| < T.radius) :
    ContDiffAt ℝ ∞ T.piola.uncurry (r,x) :=
  ((T.jac_smooth r hx).inv (T.jac_ne hx hr)).smul (T.matrix_smooth r hx)

end NavierStokes.Domain.TubeWidth
