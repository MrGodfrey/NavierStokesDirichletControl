module

public import NavierStokes.Examples.Interior
public import NavierStokes.Examples.Boundary
public import NavierStokes.Theorems.InteriorDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Interior density with a nonzero, zero-trace target

Multiplying a rigid rotation by the quadratic defining function of the ball
does not change the divergence. The resulting polynomial has zero trace.
With an error tolerance below its norm, steering from rest requires a
nonzero scalar force, in every prescribed unit direction. -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace NavierStokes.Examples

open Domain Metric

variable {d : ℕ} (i j : Fin d)

def vortex (x : Point d) : Point d := (‖x‖^2 - 1) • swirl i j x

theorem vortex_smooth : ContDiff ℝ ∞ (vortex i j) :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).smul (swirl i j).contDiff

theorem vortex_wall {x : Point d} (hx : x ∈ frontier (unitBall d).carrier) :
    vortex i j x = 0 := by
  rw [unitBall_wall,mem_sphere_zero_iff_norm] at hx
  simp [vortex,hx]

theorem vortex_solenoidal : (unitBall d).SmoothSolenoidal (vortex i j) := by
  let f := fun y : Point d => ‖y‖^2 - 1
  let A := swirl i j
  refine ⟨(vortex_smooth i j).contDiffOn,fun x _ => ?_⟩
  have hf : DifferentiableAt ℝ f x :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).differentiable (by simp : ∞ ≠ 0) _
  have he (l : Fin d) : fderiv ℝ (fun y => vortex i j y l) x (axis l) =
      fderiv ℝ f x (A x l • axis l) := by
    rw [axis_component_deriv ((vortex_smooth i j).differentiable (by simp) x)]
    change ⟪fderiv ℝ (f • ⇑A) x (axis l),axis l⟫ = _
    rw [fderiv_smul hf A.differentiableAt,A.fderiv,map_smul]
    simp [A,axis,EuclideanSpace.inner_single_right,mul_comm]
    left
    simpa [axis,EuclideanSpace.inner_single_left] using swirl_inner i j (axis l)
  simp_rw [he]
  rw [← map_sum,sum_axis,← inner_gradient_left,ball_gradient,real_inner_smul_left]
  rw [swirl_inner,mul_zero]

def vortexVelocity : (unitBall d).Velocity :=
  ((unitBall d).continuous_mem_bulk (vortex_smooth i j).continuous).toLp _

theorem vortex_ae : ⇑(vortexVelocity i j) =ᵐ[(unitBall d).bulk] vortex i j :=
  ((unitBall d).continuous_mem_bulk (vortex_smooth i j).continuous).coeFn_toLp

theorem vortex_mem [NeZero d] : vortexVelocity i j ∈ (unitBall d).V := by
  let D := unitBall d
  obtain ⟨g,ht,he⟩ := trace_of_closed_smooth (D := D) (u := vortexVelocity i j)
    (vortex_smooth i j).contDiffOn (vortex_ae i j).symm
  have hz : g = 0 := by
    apply Lp.ext
    filter_upwards [he,D.ae_boundary,Lp.coeFn_zero (Point d) 2 D.surface] with x hx hx' he'
    rw [hx,vortex_wall i j hx',he',Pi.zero_apply]
  rw [hz] at ht
  exact ⟨ht.mem_H_iff.mpr ⟨Remainder.divFree_smooth (vortex_solenoidal i j) (vortex_ae i j),
    map_zero _⟩,ht.h10⟩

variable {i j}

/-- The value on the half-axis is a nonzero multiple of the other axis. -/
theorem vortex_ne (hij : i ≠ j) : vortexVelocity i j ≠ 0 := by
  let D := unitBall d
  intro h
  have he : vortex i j =ᵐ[D.bulk] 0 := by
    have ha := (vortex_ae i j).symm
    rw [h] at ha
    exact ha.trans (Lp.coeFn_zero (Point d) 2 D.bulk)
  have hpt := Measure.eqOn_of_ae_eq (μ := volume) he (vortex_smooth i j).continuous.continuousOn
    continuousOn_const (by rw [D.isOpen.interior_eq]; exact subset_closure)
  have hm : (1/2 : ℝ) • axis j ∈ D.carrier := by
    change _ ∈ ball (0:Point d) 1
    norm_num [mem_ball,dist_zero_right,norm_smul,axis_norm]
  have hA : swirl i j (axis j) = axis i := by
    change (axis j) j • axis i - (axis j) i • axis j = _
    simp [axis,hij]
  have hc := congrArg norm (hpt hm)
  norm_num [vortex,map_smul,hA,norm_smul,axis_norm] at hc

/-- Density from rest in the full H¹ norm with nonzero output and control. -/
theorem vortex_density (hij : i ≠ j) (hd : d = 2 ∨ d = 3)
    {e : Point d} (he : ‖e‖ = 1) {Q : Set (Point d)}
    (hQ : (unitBall d).IsInteriorControl Q) {T η : ℝ} (hT : 0 < T)
    (hη : 0 < η) :
    let D := unitBall d
    let y := vortexVelocity i j
    y ∈ D.V ∧ y ≠ 0 ∧ ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl Q 0 T ζ ∧
      ζ ≠ 0 ∧ D.LerayHopf 0 (scalarForce e ζ) u 0 T ∧ u T ≠ 0 ∧
      ‖u T-y‖ < η ∧ D.SmallH1 (u T-y) η := by
  intro D y
  have : NeZero d := ⟨by omega⟩
  have hy := vortex_mem i j
  have hnz : 0 < ‖y‖ := norm_pos_iff.mpr (vortex_ne hij)
  obtain ⟨ζ,u,hζ,hu,hL,hH⟩ := interiorDensity d hd D e he Q hQ T hT 0 D.zero_mem_V.1
    y hy.1 (min η ‖y‖) (lt_min hη hnz)
  have hn : u T ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg] at hL
    exact hL.not_ge (min_le_right ..)
  obtain ⟨g,hg,hg'⟩ := hH hy
  refine ⟨hy,vortex_ne hij,ζ,u,hζ,?_,hu,hn,hL.trans_le (min_le_left ..),
    g,hg,hg'.trans_le (min_le_left ..)⟩
  intro hz
  have hf : scalarForce e ζ = 0 := by funext x; simp [scalarForce,hz]
  rw [hf] at hu
  exact hn (hu.eq_zero_of_initial_zero (right_mem_Icc.mpr hT.le))

end NavierStokes.Examples
