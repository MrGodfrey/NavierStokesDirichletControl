module

public import NavierStokes.Stress.RotationErrors
public import NavierStokes.Remainder.Rapid
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
    {B : Data D (Ioo a b) Q} {U : Field 3}

variable (B : Data D (Ioo a b) Q)

def jac (i : Index) (z : SpaceTime 3) := fderiv ℝ ((B.W i).A z.1) z.2
def jacTime (i : Index) (z : SpaceTime 3) := fderiv ℝ (jac B i) z (1,0)
def waveInt (i : Index) (ε t : ℝ) := periodicPrimitive (aFactor i) (angle (ε^2) t)
def multiplier (ε t : ℝ) (x : Point 3) : SpatialEnd 3 :=
  ∑ i, (ε^2 * waveInt i ε t) • jac B i (t,x)

theorem jac_smooth (i : Index) : ContDiff ℝ ∞ (jac B i) := spatial_smooth (B.W i).smooth

theorem jacTime_smooth (i : Index) : ContDiff ℝ ∞ (jacTime B i) :=
  ((jac_smooth B i).fderiv_right (by simp)).clm_apply contDiff_const

theorem multiplier_smooth (ε : ℝ) : ContDiff ℝ ∞ (Function.uncurry (multiplier B ε)) := by
  change ContDiff ℝ ∞ (fun z : SpaceTime 3 => ∑ i, (ε^2 * waveInt i ε z.1) • jac B i z)
  exact ContDiff.sum fun i _ => ((contDiff_const (c := ε^2)).mul
    ((aFactor_trig i).primitive_spec.1.smooth.comp ((angle_smooth _).comp contDiff_fst))).smul
      (jac_smooth B i)

theorem waveInt_deriv (i : Index) (he : 0 < ε) (t : ℝ) :
    HasDerivAt (fun s => ε^2 * waveInt i ε s)
      ((ε^2)⁻¹ * aFactor i (angle (ε^2) t)) t := by
  have ha : HasDerivAt (angle (ε^2)) (1 / (ε^2)^2) t := (hasDerivAt_id' t).div_const _
  have hh := (((aFactor_trig i).primitive_spec.2.2 (angle (ε^2) t)).comp t ha).const_mul (ε^2)
  rw [aFactor_zero,sub_zero,show ε^2 * (aFactor i (angle (ε^2) t) * (1 / (ε^2)^2)) =
      (ε^2)⁻¹ * aFactor i (angle (ε^2) t) by field_simp] at hh
  exact hh

theorem multiplier_deriv (he : 0 < ε) (t : ℝ) (x : Point 3) :
    deriv (fun s => multiplier B ε s x) t - (ε^2)⁻¹ • fderiv ℝ (spinSignal B (ε^2) t) x =
      ∑ i, (ε^2 * waveInt i ε t) • jacTime B i (t,x) := by
  have hd (i : Index) : HasDerivAt (fun s => jac B i (s,x)) (jacTime B i (t,x)) t :=
    ((jac_smooth B i).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      (f := fun s => (s,x)) (f' := (1,0)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (waveInt_deriv i he t).smul (hd i))
  have hs : fderiv ℝ (spinSignal B (ε^2) t) x =
      ∑ i, aFactor i (angle (ε^2) t) • jac B i (t,x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [spinSignal,Data.A,synthesis_deriv _ (fun i => Regular.slice (B.W i).smooth _)]
    simp only [sum_apply,smul_apply,jac]
  rw [show deriv (fun s => multiplier B ε s x) t = _ from hh.deriv,hs,Finset.smul_sum]
  simp only [mul_smul,Finset.sum_add_distrib,add_sub_cancel_right]

theorem multiplier_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
      ‖multiplier B ε t x‖ ≤ K ∧
      ‖deriv (fun s => multiplier B ε s x) t - (ε^2)⁻¹ • fderiv ℝ (spinSignal B (ε^2) t) x‖ ≤ K := by
  choose A hA ha using fun i => (aFactor_trig i).primitive_spec.1.bounded
  have hk := (isCompact_Icc (a := a) (b := b)).prod D.compact_closure
  choose J hj using fun i => hk.exists_bound_of_continuousOn (jac_smooth B i).continuous.continuousOn
  choose L hl using fun i => hk.exists_bound_of_continuousOn (jacTime_smooth B i).continuous.continuousOn
  refine ⟨∑ i, A i * (|J i|+|L i|),Finset.sum_nonneg fun i _ =>
    mul_nonneg (hA i) (by positivity),?_⟩
  intro ε he h₁ t ht x hx
  have hw (i : Index) : ‖ε^2 * waveInt i ε t‖ ≤ A i := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ he.le h₁)).trans (ha _ _)
  rw [multiplier_deriv B he]
  constructor
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul]
    exact mul_le_mul (hw i) ((hj i (t,x) ⟨ht,hx⟩).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _)))) (norm_nonneg _) (hA i)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul (hw i) ((hl i (t,x) ⟨ht,hx⟩).trans ((le_abs_self _).trans
    (le_add_of_nonneg_left (abs_nonneg _)))) (norm_nonneg _) (hA i)

end
end NavierStokes.Stress.Rotation
