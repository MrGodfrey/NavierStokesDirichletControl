module

public import NavierStokes.Linear.Reflection
import Mathlib.Tactic.Linarith

/-!
# Forward and reversed strong solutions

The drifts are only required to be adjoints on the embedded form domain.
In particular gradients invisible to solenoidal tests do not affect
the argument. Time reversal is included in the coefficient relation.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b : ℝ} {x y : V} {f d e : ℝ → H} {w u : ℝ → V}
    {B C : ℝ → V →L[ℝ] H}

def Dual (i : V →L[ℝ] H) (a b : ℝ) (B C : ℝ → V →L[ℝ] H) : Prop :=
  ∀ t ∈ Icc a b, ∀ v z, ⟪i z,B t v⟫ = ⟪i v,C (reflect a b t) z⟫

variable [CompleteSpace H]

theorem Dual.deriv_pairing (h : Dual i a b B C) (hab : a ≤ b)
    (hw : Solution i B a b x f w d) (hu : Solution i C a b y 0 u e) :
    ∀ᵐ t ∂timeMeasure a b, deriv (fun s => ⟪i (w s),i (u (reflect a b s))⟫) t =
      ⟪f t,i (u (reflect a b t))⟫ := by
  filter_upwards [hw.strong.derivative hab,hu.reflected_derivative hab,
    hw.strong.equation,reflect_ae hu.strong.equation,ae_restrict_mem measurableSet_Ioo]
    with t hd he hw' hu' ht
  have h₁ := hw' (u (reflect a b t))
  have h₂ := hu' (w t)
  rw [rhs,inner_add_right,h t (Ioo_subset_Icc_self ht),
    real_inner_comm (w t),real_inner_comm (f t),real_inner_comm (d t)] at h₁
  rw [rhs,Pi.zero_apply,zero_add] at h₂
  have h₃ := hd.inner ℝ he
  simp only [Function.comp_def,inner_neg_right] at h₃
  rw [h₃.deriv]
  linarith only [h₁,h₂]

theorem Dual.pairing (h : Dual i a b B C) (hab : a ≤ b)
    (hw : Solution i B a b x f w d) (hu : Solution i C a b y 0 u e) :
    ⟪i (w b),i y⟫ = ⟪i x,i (u b)⟫ +
      ∫ t, ⟪f t,i (u (reflect a b t))⟫ ∂timeMeasure a b := by
  have he := (Energy.ac_inner_paths (hw.strong.ac hab)
    (hu.reflected_ac hab)).integral_deriv_eq_sub
  simp only [Function.comp_def] at he
  rw [intervalIntegral.integral_of_le hab,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    integral_congr_ae (h.deriv_pairing hab hw hu),
    reflect_right,reflect_left,hw.strong.initial,hu.strong.initial] at he
  rw [he,add_sub_cancel]

end NavierStokes.Linear
