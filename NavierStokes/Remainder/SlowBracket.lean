module

public import NavierStokes.Potential.MotionApprox
public import NavierStokes.Layers.CollarJacobi
public import NavierStokes.Spaces.HighWallTrace
import Mathlib.Tactic.Abel

/-! # Lie brackets with a tangent velocity preserve the Dirichlet condition -/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {A W : Point d → Point d} {x : Point d}

def lieVelocity (A W : Point d → Point d) (x : Point d) :=
  fderiv ℝ W x (A x) - fderiv ℝ A x (W x)

theorem lieVelocity_smooth (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (lieVelocity A W) :=
  ((hW.fderiv_right (by simp)).clm_apply hA).sub ((hA.fderiv_right (by simp)).clm_apply hW)

theorem lieVelocity_zero (hW : ContDiff ℝ ∞ W)
    (hz : EqOn W 0 (frontier D.carrier)) (hx : x ∈ frontier D.carrier)
    (ht : ⟪D.normal x,A x⟫ = 0) : lieVelocity A W x = 0 := by
  obtain ⟨γ,h0,hd,hγ⟩ := wall_curve hx ht
  have hm := ((hW.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hd
  rw [h0] at hm
  have he : (W ∘ γ) =ᶠ[𝓝 0] fun _ => (0 : Point d) := hγ.mono fun _ h => hz h
  rw [lieVelocity,hz hx,Pi.zero_apply,map_zero,sub_zero]
  exact hm.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem trace_fderiv (h : DifferentiableAt ℝ A x) :
    Piola.tr (fderiv ℝ A x) = ∑ i, fderiv ℝ (fun y => A y i) x (axis i) := by
  rw [Piola.tr_eq_sum]
  simp only [axis_component_deriv h]
  simp [axis,EuclideanSpace.inner_single_right]

theorem SmoothSolenoidal.trace_second (h : D.SmoothSolenoidal A)
    (hA : ContDiff ℝ ∞ A) (hx : x ∈ D.carrier) (v : Point d) :
    Piola.tr (fderiv ℝ (fderiv ℝ A) x v) = 0 := by
  let T := (Piola.tr (d := d)).toContinuousLinearMap
  have he : (T ∘ fderiv ℝ A) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact (trace_fderiv (hA.differentiable (by simp) y)).trans (h.div y hy)
  have ht := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_apply,fderiv_comp x T.differentiableAt
    ((hA.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x),T.fderiv] at ht
  exact DFunLike.congr_fun ht v

theorem lieVelocity_derivative (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W) (x : Point d) :
    fderiv ℝ (lieVelocity A W) x =
      (fderiv ℝ W x ∘L fderiv ℝ A x + fderiv ℝ (fderiv ℝ W) x (A x)) -
      (fderiv ℝ A x ∘L fderiv ℝ W x + fderiv ℝ (fderiv ℝ A) x (W x)) := by
  have ha := hA.differentiable (by simp) x
  have hw := hW.differentiable (by simp) x
  have ha' := (hA.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hw' := (hW.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  apply ContinuousLinearMap.ext
  intro v
  unfold lieVelocity
  rw [fderiv_fun_sub (hw'.clm_apply ha) (ha'.clm_apply hw),
    fderiv_clm_apply hw' ha,fderiv_clm_apply ha' hw]
  simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    (hW.contDiffAt.isSymmSndFDerivAt (by simp)).eq v (A x),
    (hA.contDiffAt.isSymmSndFDerivAt (by simp)).eq v (W x)]

theorem lieVelocity_solenoidal (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W)
    (ha : D.SmoothSolenoidal A) (hw : D.SmoothSolenoidal W) :
    D.SmoothSolenoidal (lieVelocity A W) := by
  have hs := lieVelocity_smooth hA hW
  refine ⟨hs.contDiffOn,fun x hx => ?_⟩
  rw [← trace_fderiv (hs.differentiable (by simp) x),lieVelocity_derivative hA hW,
    map_sub,map_add,map_add,ha.trace_second hA hx,hw.trace_second hW hx,
    Piola.tr_comp,sub_self]

def lieLower (A W : Point d → Point d) (i : Fin d) (x : Point d) :=
  fderiv ℝ W x (fderiv ℝ A x (axis i)) - fderiv ℝ A x (fderiv ℝ W x (axis i)) -
    fderiv ℝ (fderiv ℝ A) x (W x) (axis i)

theorem lieVelocity_column (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W)
    (i : Fin d) (x : Point d) :
    fderiv ℝ (lieVelocity A W) x (axis i) =
      fderiv ℝ (fun y => fderiv ℝ W y (axis i)) x (A x) + lieLower A W i x := by
  have hw' := (hW.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [lieVelocity_derivative hA hW,fderiv_clm_apply hw' (differentiableAt_const _)]
  simp [lieLower]
  abel

end NavierStokes.Domain
