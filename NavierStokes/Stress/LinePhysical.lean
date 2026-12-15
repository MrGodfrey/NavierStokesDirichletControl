module

public import NavierStokes.Stress.LineTime
public import NavierStokes.Stress.SignFields
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Domain

variable {d : ℕ}

def atTime (f : Smooth (SpaceTime d)) (t : ℝ) (x : Point d) := ev (t,x) f

def assemble (A : Fin d → Smooth (SpaceTime d)) (t : ℝ) (x : Point d) : Point d :=
  WithLp.toLp 2 (fun i => atTime (A i) t x)

theorem assemble_smooth (A : Fin d → Smooth (SpaceTime d)) :
    ContDiff ℝ ∞ (Function.uncurry (assemble A)) :=
  contDiff_euclidean.mpr fun i => regular (A i)

theorem atTime_smooth (f : Smooth (SpaceTime d)) (t : ℝ) :
    ContDiff ℝ ∞ (atTime f t) := (regular f).comp (contDiff_const.prodMk contDiff_id)

theorem assemble_slice (A : Fin d → Smooth (SpaceTime d)) (t : ℝ) :
    ContDiff ℝ ∞ (assemble A t) := contDiff_euclidean.mpr fun i => atTime_smooth (A i) t

theorem atTime_deriv (f : Smooth (SpaceTime d)) (t : ℝ) (x : Point d) (i : Fin d) :
    fderiv ℝ (atTime f t) x (axis i) = ev (t,x) ((spatialAxes d).d i f) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  change fderiv ℝ (f.val ∘ fun y => (t,y)) x (axis i) = _
  rw [((diff f (t,x)).hasFDerivAt.comp x h).fderiv,ContinuousLinearMap.comp_apply]
  simp [spatialAxes_apply,axis]

theorem atTime_grad (f : Smooth (SpaceTime d)) (t : ℝ) (x : Point d) (i : Fin d) :
    gradient (atTime f t) x i = ev (t,x) ((spatialAxes d).d i f) := by
  rw [← NavierStokes.Potential.inner_axis,inner_gradient_left,atTime_deriv]

theorem assemble_deriv (A : Fin d → Smooth (SpaceTime d)) (t : ℝ)
    (x : Point d) (i j : Fin d) :
    fderiv ℝ (assemble A t) x (axis j) i = ev (t,x) ((spatialAxes d).d j (A i)) := by
  rw [← atTime_deriv]
  change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ assemble A t) x (axis j)
  rw [fderiv_comp x (EuclideanSpace.proj i).differentiableAt
    ((assemble_slice A t).differentiable (by simp) x),ContinuousLinearMap.fderiv]
  rfl

theorem assemble_norm (A : Fin d → Smooth (SpaceTime d)) (t : ℝ) :
    (fun y => ‖assemble A t y‖ ^ 2) = atTime (∑ j, A j ^ 2) t := by
  funext y
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,atTime,map_sum,map_pow]
  rfl

theorem assemble_mean (A : Fin d → Smooth (SpaceTime d)) (t : ℝ) (x : Point d) (i : Fin d) :
    Domain.meanForce (assemble A t) x i = ev (t,x) (meanForce (spatialAxes d).d A i) := by
  have hd : fderiv ℝ (assemble A t) x (assemble A t x) i =
      ∑ j, ev (t,x) (A j) * ev (t,x) ((spatialAxes d).d j (A i)) := by
    conv_lhs => rw [← sum_axis (assemble A t x)]
    rw [← NavierStokes.Potential.inner_axis]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,NavierStokes.Potential.inner_axis,assemble_deriv]
    rfl
  rw [Domain.meanForce_eq,assemble_norm]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hd,atTime_grad,meanForce,
    map_sub,map_smul,map_mul,map_sum]

theorem meanForce_scale {A : Point d → Point d} {x : Point d} (ha : DifferentiableAt ℝ A x)
    (r : ℝ) : Domain.meanForce (r • A) x = r ^ 2 • Domain.meanForce A x := by
  have he : (fun y => ‖(r • A) y‖ ^ 2) = r^2 • (fun y => ‖A y‖ ^ 2) := by
    funext y
    simp [norm_smul,mul_pow]
  have hd : DifferentiableAt ℝ (fun y => ‖A y‖ ^ 2) x := by simpa using ha.inner ℝ ha
  have hg : gradient (r^2 • fun y => ‖A y‖ ^ 2) x = r^2 • gradient (fun y => ‖A y‖ ^ 2) x := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,
      fderiv_const_smul hd,smul_apply,smul_eq_mul]
  rw [Domain.meanForce_eq,Domain.meanForce_eq,he,hg,fderiv_const_smul ha,
    smul_apply,Pi.smul_apply,map_smul]
  module

theorem meanForce_congr {A B : Point d → Point d} {x : Point d} (he : A =ᶠ[𝓝 x] B) :
    Domain.meanForce A x = Domain.meanForce B x := by
  have h : (fun y => ‖A y‖ ^ 2) =ᶠ[𝓝 x] (fun y => ‖B y‖ ^ 2) :=
    he.mono fun _ hy => by dsimp only;rw [hy]
  rw [Domain.meanForce_eq,Domain.meanForce_eq,he.fderiv_eq,he.eq_of_nhds,
    gradient,gradient,h.fderiv_eq]

end
end NavierStokes.Stress.Line
