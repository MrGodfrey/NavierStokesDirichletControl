module

public import NavierStokes.BoundaryLocal.Cutoff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # Cancellation of the initial mass by the first time ramp -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Boundary

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b c h : ℝ} {x y : V} {d e : ℝ → H} {w u : ℝ → V}
    {B C : ℝ → V →L[ℝ] H}

theorem Dual.constant (h : Dual i a b B C) (hab : a ≤ b)
    (hw : Solution i B a b x 0 w d) (hu : Solution i C a b y 0 u e) :
    ∀ t ∈ Icc a b, ⟪i (w t),i (u (reflect a b t))⟫ = ⟪i x,i (u b)⟫ := by
  let g := fun t => ⟪i (w t),i (u (reflect a b t))⟫
  have hg : AbsolutelyContinuousOnInterval g a b :=
    Energy.ac_inner_paths (hw.strong.ac hab) (hu.reflected_ac hab)
  have hd : ∀ᵐ t ∂timeMeasure a b, HasDerivAt g 0 t := by
    filter_upwards [hw.strong.derivative hab,hu.reflected_derivative hab,
      h.deriv_pairing hab hw hu] with t ht he hq
    have ha : DifferentiableAt ℝ g t := (ht.inner ℝ he).differentiableAt
    have hb : deriv g t = 0 := hq.trans (by simp)
    exact hb ▸ ha.hasDerivAt
  rw [timeMeasure,Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd
  obtain ⟨r,hr⟩ := hg.const_of_ae_hasDerivAt_zero
    (by rw [uIcc_of_le hab];exact (ae_restrict_iff' measurableSet_Icc).mp hd)
  have he := hr a left_mem_uIcc
  simp only [g,reflect_left,hw.strong.initial] at he
  exact fun t ht => (hr t (Icc_subset_uIcc ht)).trans he.symm

theorem Boundary.ramp_nonneg (hh : 0 < h) (c t : ℝ) : 0 ≤ deriv (ramp c h) t := by
  have hm : Monotone (ramp c h) := fun _ _ he =>
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left
      (sub_le_sub he le_rfl) (by positivity))
  exact hm.deriv_nonneg

theorem Boundary.ramp_continuous (c h : ℝ) : Continuous (deriv (ramp c h)) :=
  ((ramp_smooth _ _).of_le (by simp : ∞ + 1 ≤ ∞)).deriv'.continuous

theorem Boundary.ramp_mass (hh : 0 < h) (hac : a ≤ c) (hcb : c+h ≤ b) :
    ∫ r, deriv (ramp c h) r ∂timeMeasure a b = 1 := by
  have hab : a ≤ b := by linarith
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := ramp c h) (f' := deriv (ramp c h))
    (fun r _ => ((ramp_smooth _ _).differentiable (by simp) r).hasDerivAt)
    ((ramp_continuous _ _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    ramp_left hh hac,ramp_right hh hcb,sub_zero] at he
  exact he

end NavierStokes.Linear
