module

public import NavierStokes.Potential.MotionProjection
import Mathlib.Tactic.Ring

/-! # Gradient transport and the Bernoulli cancellation -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {q : ℝ → Point d → ℝ}
  {x : Point d} {f : Point d → ℝ} {A : Point d → Point d}

theorem gradient_differentiable (h : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (gradient f) x :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.differentiableAt.comp x
    ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))

theorem gradient_adjoint (h : ContDiffAt ℝ ∞ f x) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient f) x) = fderiv ℝ (gradient f) x := by
  have he (u v : Point d) :
      ⟪fderiv ℝ (gradient f) x u,v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
    have he : (fun y => ⟪gradient f y,v⟫) = fun y => fderiv ℝ f y v :=
      funext fun _ => inner_gradient_left
    have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have H := DFunLike.congr_fun (congrArg (fun g => fderiv ℝ g x) he) u
    rw [fderiv_inner_apply ℝ (gradient_differentiable h) (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)] at H
    simpa using H
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm,he,he]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem gradient_transport (h : ContDiffAt ℝ ∞ f x) (ha : DifferentiableAt ℝ A x) :
    gradient (fun y => ⟪A y,gradient f y⟫) x =
      fderiv ℝ (gradient f) x (A x) +
        ContinuousLinearMap.adjoint (fderiv ℝ A x) (gradient f x) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,fderiv_inner_apply ℝ ha (gradient_differentiable h),inner_add_left,
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm (fderiv ℝ A x v)]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_left,gradient_adjoint h]

def kinetic (A : Point d → Point d) (x : Point d) := (2:ℝ)⁻¹ * ⟪A x,A x⟫

theorem kinetic_gradient (ha : DifferentiableAt ℝ A x) :
    gradient (kinetic A) x = ContinuousLinearMap.adjoint (fderiv ℝ A x) (A x) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,ContinuousLinearMap.adjoint_inner_left]
  change fderiv ℝ ((2:ℝ)⁻¹ • (fun y => ⟪A y,A y⟫)) x v = _
  rw [fderiv_const_smul (ha.inner ℝ ha),smul_apply,smul_eq_mul,fderiv_inner_apply ℝ ha ha,
    real_inner_comm (fderiv ℝ A x v)]
  ring

namespace ScalarFamily

theorem time_smooth (h : D.ScalarFamily q) :
    D.ScalarFamily (fun t x => deriv (fun s => q s x) t) :=
  h.dt.smooth.congr fun p hp => (h.hasDerivAt hp.2 p.1).deriv

theorem gradient_smooth (h : D.ScalarFamily q) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => gradientWithin (q t) (closure D.carrier)))
      (univ ×ˢ closure D.carrier) :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp_contDiffOn
    (ReturnMotion.spatial_diff_smooth h.smooth)

theorem gradient_time (h : D.ScalarFamily q) (t : ℝ) (hx : x ∈ D.carrier) :
    HasDerivAt (fun s => gradient (q s) x)
      (gradient (fun y => deriv (fun s => q s y) t) x) t := by
  let g := fun s => gradient (q s) x
  have he : g = fun s => gradientWithin (q s) (closure D.carrier) x := by
    funext s
    rw [gradientWithin,fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx)
      subset_closure)]
    rfl
  have hd : DifferentiableAt ℝ g t := by
    rw [he]
    exact (ReturnMotion.time_partial ((ReturnMotion.smooth_at h.gradient_smooth t hx).differentiableAt
      (by simp))).differentiableAt
  suffices ht : deriv g t = gradient (fun y => deriv (fun s => q s y) t) x by
    rw [← ht]
    exact hd.hasDerivAt
  apply ext_inner_right ℝ
  intro v
  have ha := hd.hasDerivAt.inner ℝ (hasDerivAt_const t v)
  have hf : (fun s => ⟪g s,v⟫) = fun s => fderiv ℝ (q s) x v :=
    funext fun _ => inner_gradient_left
  rw [hf,inner_zero_right,zero_add] at ha
  rw [inner_gradient_left]
  exact ha.unique (ReturnMotion.spatial_hasDerivAt h.smooth t hx v)

end ScalarFamily

end NavierStokes.Domain
