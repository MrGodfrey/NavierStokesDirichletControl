module

public import NavierStokes.NormalWave.Eikonal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The incoming root of the boundary symbol

Use a linear real phase on the wall and the inward signed distance.
The square root is chosen with positive real value.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {D : Domain d} (T : D.TubeWidth) (e : Point d) {x : Point d}

def depth (x : Point d) : ℂ := ofRealCLM (T.depth x)

def plane (x : Point d) : ℂ := I * ofRealCLM ⟪e,x⟫

def slope (x : Point d) : ℝ := ⟪e,T.inward x⟫

def speed (x : Point d) : ℝ := Real.sqrt (1 - (slope T e x)^2)

def root (x : Point d) : ℂ := -ofRealCLM (speed T e x) - I * ofRealCLM (slope T e x)

def patch : Set (Point d) := {x | x ∈ T.tube ∧ 1/2 < speed T e x}

theorem depth_smooth (hx : x ∈ T.tube) : ContDiffAt ℝ ∞ (depth T) x :=
  ofRealCLM.contDiff.contDiffAt.comp x (T.depth_smooth hx)

theorem plane_smooth : ContDiff ℝ ∞ (plane e) :=
  contDiff_const.mul (ofRealCLM.contDiff.comp ((innerSL ℝ e).contDiff))

theorem slope_smooth (hx : x ∈ T.tube) : ContDiffAt ℝ ∞ (slope T e) x :=
  (innerSL ℝ e).contDiff.contDiffAt.comp x (T.inward_smooth hx)

theorem speed_pos (hx : x ∈ patch T e) : 0 < 1 - (slope T e x)^2 :=
  Real.sqrt_pos.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) hx.2)

theorem speed_smooth (hx : x ∈ patch T e) : ContDiffAt ℝ ∞ (speed T e) x :=
  (contDiffAt_const.sub ((slope_smooth T e hx.1).pow 2)).sqrt (speed_pos T e hx).ne'

theorem root_smooth (hx : x ∈ patch T e) : ContDiffAt ℝ ∞ (root T e) x :=
  (ofRealCLM.contDiff.contDiffAt.comp x (speed_smooth T e hx)).neg.sub
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp x (slope_smooth T e hx.1)))

theorem patch_open : IsOpen (patch T e) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact inter_mem (T.isOpen_tube.mem_nhds hx.1)
    ((speed_smooth T e hx).continuousAt.eventually (lt_mem_nhds hx.2))

theorem patch_center (hx : x ∈ frontier D.carrier) (he : ⟪e,D.normal x⟫ = 0) :
    x ∈ patch T e := by
  refine ⟨T.wall_subset hx,?_⟩
  norm_num [speed,slope,T.inward_wall hx,inner_neg_right,he]

theorem depth_deriv (hx : x ∈ T.tube) (v : Point d) :
    fderiv ℝ (depth T) x v = ⟪T.inward x,v⟫ := by
  have h := ofRealCLM.hasFDerivAt.comp x ((T.depth_smooth hx).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (ofRealCLM ∘ T.depth) x v = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,T.depth_deriv hx]
  rfl

theorem plane_deriv (x v : Point d) : fderiv ℝ (plane e) x v = I * ⟪e,v⟫ := by
  have h := (ofRealCLM.hasFDerivAt.comp x (innerSL ℝ e).hasFDerivAt).const_mul I
  rw [show plane e = fun x => I * (ofRealCLM ∘ innerSL ℝ e) x from rfl,h.fderiv]
  rfl

theorem axes (v : Point d) (i : Fin d) : ⟪v,axis i⟫ = v i := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem sum_axes (v w : Point d) : ∑ i, (v i : ℂ) * (w i : ℂ) = (⟪v,w⟫ : ℂ) := by
  simp only [PiLp.inner_apply,Real.inner_apply,ofReal_sum,ofReal_mul]

theorem pair_plane (he : ‖e‖ = 1) (x : Point d) : pair (plane e) (plane e) x = -1 := by
  calc
    _ = I ^ 2 * ∑ i, (e i : ℂ) * (e i : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [part,plane_deriv,axes]
      ring
    _ = -1 := by rw [sum_axes,real_inner_self_eq_norm_sq,he,one_pow,ofReal_one,mul_one,I_sq]

theorem pair_depth (hx : x ∈ T.tube) : pair (depth T) (depth T) x = 1 := by
  simp only [pair,part,depth_deriv T hx,axes,sum_axes,T.inward_self hx,ofReal_one]

theorem pair_mixed (hx : x ∈ T.tube) : pair (plane e) (depth T) x = I * slope T e x := by
  simp only [pair,part,plane_deriv,depth_deriv T hx,axes,mul_assoc,← Finset.mul_sum,sum_axes]
  rfl

theorem root_transverse (hx : x ∈ patch T e) :
    pair (plane e) (depth T) x + root T e x * pair (depth T) (depth T) x ≠ 0 := by
  have h : 0 < speed T e x := lt_trans (by norm_num : (0:ℝ) < 1/2) hx.2
  rw [pair_mixed T e hx.1,pair_depth T hx.1,mul_one,root,ofRealCLM_apply,
    ofRealCLM_apply,add_sub_cancel,neg_ne_zero,ofReal_ne_zero]
  exact h.ne'

theorem root_isotropic (he : ‖e‖ = 1) (hx : x ∈ patch T e) :
    pair (plane e) (plane e) x + 2 * root T e x * pair (plane e) (depth T) x +
      root T e x ^ 2 * pair (depth T) (depth T) x = 0 := by
  have hr : (speed T e x : ℂ)^2 = 1 - (slope T e x : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (speed_pos T e hx).le)
  rw [pair_plane e he,pair_mixed T e hx.1,pair_depth T hx.1,root,ofRealCLM_apply,ofRealCLM_apply]
  linear_combination hr - (slope T e x : ℂ)^2 * I_sq

end NavierStokes.NormalWave
