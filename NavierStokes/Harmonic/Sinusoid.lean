module

public import NavierStokes.Harmonic.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A graph-valued oscillatory trial field

At each time the projected cosine and sine amplitudes solve the two
stationary equations exactly. The remaining forcing has only slow
derivatives of the amplitudes and the drift. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


open Real

variable (i) (ν : ℝ) (A P H₀ : ℝ → H)

def forcing (ν : ℝ) (P H₀ : ℝ → H) (t : ℝ) :=
  cos (ν*t) • P t - (ν * sin (ν*t)) • H₀ t

def response (t : ℝ) :=
  cos (ν*t) • cosineV i ν (A t) - sin (ν*t) • sineV i ν (A t)

def responseRate (t : ℝ) :=
  cos (ν*t) • i (cosineV i ν (deriv A t)) -
    sin (ν*t) • i (sineV i ν (deriv A t)) -
    (ν * sin (ν*t)) • i (cosineV i ν (A t)) -
    (ν * cos (ν*t)) • i (sineV i ν (A t))

def realPart (B : ℝ → V →L[ℝ] H) : ℝ → H :=
  P + (fun t => B t (cosineV i ν (A t))) - (i ∘L cosineV i ν) ∘ deriv A

def imagPart (B : ℝ → V →L[ℝ] H) : ℝ → H :=
  (i ∘L sineV i ν) ∘ deriv A - (fun t => B t (sineV i ν (A t)))

def residual (B : ℝ → V →L[ℝ] H) : ℝ → H :=
  (fun t => cos (ν*t) • realPart i ν A P B t) +
    (fun t => sin (ν*t) • imagPart i ν A B t)

theorem response_deriv (hA : ContDiff ℝ 1 A) (t : ℝ) :
    HasDerivAt (i ∘ response i ν A) (responseRate i ν A t) t := by
  have hv := (hasDerivAt_id' t).const_mul ν
  have ha := (hA.differentiable (by norm_num) t).hasDerivAt
  have hc := (cosineV i ν).hasFDerivAt.comp_hasDerivAt t ha
  have hs := (sineV i ν).hasFDerivAt.comp_hasDerivAt t ha
  apply (i.hasFDerivAt.comp_hasDerivAt t ((hv.cos.smul hc).sub (hv.sin.smul hs))).congr_deriv
  simp only [Function.comp_apply,map_sub,map_add,map_smul,responseRate]
  module

theorem test_identity (t : ℝ) (z : V)
    (he : ⟪i z,A t⟫ = ⟪i z,H₀ t⟫) :
    ⟪z,response i ν A t⟫ + ⟪i z,responseRate i ν A t⟫ =
      ⟪i z,Linear.rhs B (forcing ν P H₀ - residual i ν A P B) (response i ν A) t⟫ := by
  have hc : ⟪z,cosineV i ν (A t)⟫ = ν * ⟪i z,sine i ν (A t)⟫ := by
    change ⟪z,ν • i.adjoint (sine i ν (A t))⟫ = _
    rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  have hs : ⟪z,sineV i ν (A t)⟫ = ν * ⟪i z,cosine i ν (A t)⟫ := by
    change ⟪z,ν • i.adjoint (cosine i ν (A t))⟫ = _
    rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  simp only [response,responseRate,Linear.rhs,Pi.sub_apply,Pi.add_apply,forcing,residual,
    realPart,imagPart,Function.comp_apply,ContinuousLinearMap.comp_apply,map_sub,map_smul,
    inner_sub_right,inner_add_right,real_inner_smul_right,hc,hs,cosine_mass,sine_mass,he]
  ring

theorem response_solution (hA : ContDiff ℝ 1 A) (h₀ : A a = 0)
    (he : ∀ t ∈ Icc a b, ∀ z, ⟪i z,A t⟫ = ⟪i z,H₀ t⟫) :
    Linear.Solution i B a b 0 (forcing ν P H₀ - residual i ν A P B)
      (response i ν A) (responseRate i ν A) := by
  have h : Continuous A := hA.continuous
  have h' := hA.continuous_deriv (by norm_num)
  have hr : Continuous (responseRate i ν A) := by unfold responseRate; fun_prop
  have h₁ : response i ν A a = 0 := by simp [response,h₀]
  refine ⟨h₁,?_,(Energy.Galerkin.continuous_memLp_two hr.continuousOn).mono_measure
    (Measure.restrict_mono_set _ Ioo_subset_Icc_self),fun t ht => ?_,?_⟩
  · unfold response
    fun_prop
  · have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => response_deriv i ν A hA r) (hr.intervalIntegrable a t)
    rw [intervalIntegral.integral_of_le ht.1,Function.comp_apply,Function.comp_apply,h₁] at hx
    rw [hx,add_sub_cancel]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z
  exact test_identity i ν A P H₀ t z (he t (Ioo_subset_Icc_self ht) z)

end NavierStokes.Harmonic
