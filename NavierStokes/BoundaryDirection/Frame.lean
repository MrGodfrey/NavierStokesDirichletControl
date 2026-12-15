module

public import NavierStokes.NormalWave.Direction
public import NavierStokes.Spaces.HighWall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A local frame of travelling-wave directions on the wall

Project the axes at the center and discard zero projections. A nearby
tangent vector is first moved back into the fixed tangent plane along
the current normal. Its coordinates give a smooth linear decomposition.
The two signs of each direction will carry different odd frequencies.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain NormalWave

variable {d : ℕ} {D : Domain d} {x z : Point d}

def project (n : Point d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n

theorem project_apply (n w : Point d) : project n w = w - ⟪n,w⟫ • n := rfl

theorem project_tangent {n w : Point d} (h : ⟪n,w⟫ = 0) : project n w = w := by
  rw [project_apply,h,zero_smul,sub_zero]

theorem project_normal {n : Point d} (h : ‖n‖ = 1) : project n n = 0 := by
  rw [project_apply,real_inner_self_eq_norm_sq,h,one_pow,one_smul,sub_self]

abbrev Index (D : Domain d) (z : Point d) := {i : Fin d // D.wallAxis i z ≠ 0}

def axisDir (i : Index D z) : Point d := ‖D.wallAxis i z‖⁻¹ • D.wallAxis i z

theorem axisDir_unit (i : Index D z) : ‖axisDir i‖ = 1 := by
  rw [axisDir,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr i.property)]

theorem axisDir_tangent (hz : z ∈ frontier D.carrier) (i : Index D z) :
    ⟪axisDir i,D.normal z⟫ = 0 := by
  rw [real_inner_comm,axisDir,real_inner_smul_right,D.wallAxis_tangent _ hz,mul_zero]

theorem axes_span [Fintype (Index D z)] (hz : z ∈ frontier D.carrier)
    {w : Point d} (hw : ⟪D.normal z,w⟫ = 0) :
    ∑ i : Index D z, w i • D.wallAxis i z = w := by
  classical
  let p := fun i => D.wallAxis i z ≠ 0
  let s := Finset.univ.filter p
  have hs : ∀ i, i ∈ s ↔ p i := by simp [s]
  rw [← Finset.sum_subtype s hs (fun i => w i • D.wallAxis i z)]
  have h : ∑ i ∈ s, w i • D.wallAxis i z = ∑ i, w i • D.wallAxis i z :=
    Finset.sum_filter_of_ne (fun i _ hi h => hi (by rw [h,smul_zero]))
  rw [h]
  calc
    _ = ∑ i, project (D.normal z) (w i • axis i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,project_apply,wallAxis,D.normalExtension_eq hz,NormalWave.axes]
    _ = _ := by rw [← map_sum,sum_axis,project_tangent hw]

/-- The vector in the center tangent plane projecting onto the specified vector. -/
def pull (D : Domain d) (z x w : Point d) : Point d :=
  w - (⟪D.normal z,w⟫ / ⟪D.normal z,D.normalExtension x⟫) • D.normalExtension x

theorem pull_eq (hx : x ∈ frontier D.carrier)
    (hp : ⟪D.normal z,D.normalExtension x⟫ ≠ 0) {w : Point d} (hw : ⟪D.normal x,w⟫ = 0) :
    ⟪D.normal z,pull D z x w⟫ = 0 ∧ project (D.normal x) (pull D z x w) = w := by
  constructor
  · rw [pull,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hp,sub_self]
  rw [pull,map_sub,map_smul,project_tangent hw,D.normalExtension_eq hx,
    project_normal (D.normal_unit hx),smul_zero,sub_zero]

variable (T : D.TubeWidth)

def coefficient (i : Index D z) (x w : Point d) : ℝ :=
  pull D z x w i * ‖D.wallAxis i z‖ * speed T (axisDir i) x

theorem one_axis (i : Index D z) (hx : x ∈ frontier D.carrier)
    (hv : x ∈ patch T (axisDir i)) (w : Point d) :
    coefficient T i x w • direction D (axisDir i) x =
      project (D.normal x) (pull D z x w i • D.wallAxis i z) := by
  have hs : speed T (axisDir i) x ≠ 0 :=
    (lt_trans (by norm_num : (0:ℝ) < 1/2) hv.2).ne'
  have hn : ‖D.wallAxis i z‖ • axisDir i = D.wallAxis i z := by
    rw [axisDir,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr i.property),one_smul]
  rw [coefficient,direction,← speed_eq T (axisDir_unit i) hx,smul_smul,
    mul_inv_cancel_right₀ hs,← project_apply,← smul_smul,← map_smul,hn,map_smul]

theorem reconstruct [Fintype (Index D z)] (hz : z ∈ frontier D.carrier)
    (hx : x ∈ frontier D.carrier) (hp : ⟪D.normal z,D.normalExtension x⟫ ≠ 0)
    (hv : ∀ i : Index D z, x ∈ patch T (axisDir i))
    {w : Point d} (hw : ⟪D.normal x,w⟫ = 0) :
    ∑ i : Index D z, coefficient T i x w • direction D (axisDir i) x = w := by
  obtain ⟨h₁,h₂⟩ := pull_eq hx hp hw
  rw [Finset.sum_congr rfl (fun i _ => one_axis T i hx (hv i) w),← map_sum,
    axes_span hz h₁,h₂]

end NavierStokes.BoundaryDirection
