module

public import NavierStokes.BoundaryDirection.MixedFixed
public import NavierStokes.Linear.Mass
public import NavierStokes.Remainder.ForceBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Energy estimates with a time-dependent majorant in the form dual. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}

open Stokes Energy Real

def DualSize (D : Domain d) (a b : ℝ) (f : D.Path) (R : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, TimeBound a b m R ∧
    ∀ᵐ t ∂timeMeasure a b, ∀ v : D.VGraph, |⟪f t,D.massInclusion v⟫| ≤ m t * ‖v‖

variable {m : ℝ → ℝ}
omit [NeZero d] in
theorem dual_energy (h : Solution D.massInclusion (G.forward D) a b 0 f w e)
    (hab : a ≤ b) (hG : BoundedDrift (G.forward D) a b M)
    (hR : TimeBound a b m R)
    (hm : ∀ᵐ t ∂timeMeasure a b, ∀ v : D.VGraph, |⟪f t,D.massInclusion v⟫| ≤ m t * ‖v‖) :
    ‖D.massInclusion (w b)‖^2 + (∫ t in a..b, ‖w t‖^2) ≤
      exp ((2*M)^2*(b-a)) * (2*R^2) := by
  let i := D.massInclusion
  let P : ℝ → ℝ := fun t => ∫ r in a..t, ‖m r‖^2
  let E := fun t => ‖i (w t)‖^2 + 2*(P b-P t)
  have hi := sq_interval hR.mem hab
  have hp : AbsolutelyContinuousOnInterval P a b := Galerkin.primitive_ac hi
  have hc : AbsolutelyContinuousOnInterval (fun _ => P b) a b :=
    (contDiff_const (𝕜 := ℝ) (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h.strong.ac hab)
  have he : AbsolutelyContinuousOnInterval E a b := by
    have hq : AbsolutelyContinuousOnInterval (fun t => ‖i (w t)‖^2) a b := by
      simpa only [i,sq,Function.comp_def,Pi.mul_def] using hn.mul hn
    exact hq.add ((hc.sub hp).const_mul 2)
  have h0 : E a ≤ 2*R^2 := by
    simp only [E,h.strong.initial,map_zero,norm_zero,P,intervalIntegral.integral_same,sub_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← norm_sq_interval hR.mem hab]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR.choose_spec 2) (by norm_num)
  have hb : E b = ‖D.massInclusion (w b)‖^2 := by simp [E,i]
  rw [← hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (exp_pos _).le)
  apply energy_scalar hab he (h.strong.continuous.norm.pow 2) (fun _ _ => sq_nonneg _)
  have hj : ∀ᵐ t ∂timeMeasure a b, HasDerivAt P (‖m t‖^2) t := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
    exact ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht')) a left_mem_uIcc
  filter_upwards [h.strong.derivative hab,h.strong.equation,hm,hj,
    ae_restrict_mem measurableSet_Ioo] with t hd ht hf hp' hmem
  have hq := hd.norm_sq
  simp only [Function.comp_def] at hq
  have hder : HasDerivAt E (2 * ⟪i (w t),e t⟫ + 2 * (0 - ‖m t‖^2)) t :=
    hq.add (((hasDerivAt_const t (P b)).sub hp').const_mul 2)
  refine ⟨hder.differentiableAt.hasDerivAt,?_⟩
  rw [hder.deriv]
  have hx := ht (w t)
  rw [rhs,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm (f t)] at hx
  have hy := (le_abs_self _).trans (hf (w t))
  have hz := (real_inner_le_norm (i (w t)) (G.forward D t (w t))).trans
    (mul_le_mul_of_nonneg_left (((G.forward D t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hG.bound _ (Ioo_subset_Icc_self hmem))
        (norm_nonneg _))) (norm_nonneg _))
  have hpos : 0 ≤ P b - P t := by
    unfold P
    rw [intervalIntegral.integral_interval_sub_left hi
      (sq_interval (hR.mem.mono_measure (timeMeasure_mono le_rfl hmem.2.le)) hmem.1.le)]
    exact intervalIntegral.integral_nonneg hmem.2.le fun _ _ => sq_nonneg _
  have hb' : 0 ≤ (2*M)^2*(P b-P t) := by positivity
  dsimp only [i] at hz
  dsimp only [E,i,Pi.pow_apply]
  rw [Real.norm_eq_abs,sq_abs]
  linarith only [hx,hy,hz,hb',sq_nonneg (‖w t‖-2*m t),
    sq_nonneg (‖w t‖-2*M*‖D.massInclusion (w t)‖),sq_nonneg (M*‖D.massInclusion (w t)‖)]

def dualCost (M : ℝ) := √(exp ((2*M)^2)*2)

omit [NeZero d] in
theorem DualSize.energy (hf : DualSize D a b f R)
    (h : Solution D.massInclusion (G.forward D) a b 0 f w e)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hG : BoundedDrift (G.forward D) a b M) :
    (∀ t ∈ Icc a b, ‖D.massInclusion (w t)‖ ≤ dualCost M * R) ∧
      TimeBound a b w (dualCost M * R) := by
  obtain ⟨m,hm,he⟩ := hf
  have hu (t : ℝ) (ht : t ∈ Icc a b) :
      ‖D.massInclusion (w t)‖^2 + (∫ r in a..t, ‖w r‖^2) ≤ (dualCost M*R)^2 := by
    have hw := h.restrict le_rfl ht.1 ht.2
    rw [h.strong.initial] at hw
    refine (dual_energy hw ht.1 (hG.restrict le_rfl ht.2)
      (hm.restrict le_rfl ht.2) (ae_mono (timeMeasure_mono le_rfl ht.2) he)).trans ?_
    unfold dualCost
    rw [mul_pow _ R,sq_sqrt (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_of_le_one_right
      (sq_nonneg _) ((sub_le_sub_right ht.2 a).trans hl))) (by positivity)
  have hR := hm.nonneg
  have hp : 0 ≤ dualCost M * R := by unfold dualCost; positivity
  refine ⟨fun t ht => le_of_pow_le_pow_left₀ two_ne_zero hp ?_,?_⟩
  · exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1
      (fun _ _ => sq_nonneg _))).trans (hu t ht)
  have hw := (Galerkin.continuous_memLp_two h.strong.continuous).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine ⟨hw,le_of_pow_le_pow_left₀ two_ne_zero hp ?_⟩
  rw [norm_sq_interval hw hab]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hu b (right_mem_Icc.mpr hab))

end NavierStokes.Linear.Boundary
