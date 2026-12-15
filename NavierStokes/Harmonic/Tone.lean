module

public import NavierStokes.Harmonic.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One integration in the fast phase

The time derivative of the amplitude may cost a full extra power
of δ⁻¹. The coefficient of the fast phase is kept explicit. -/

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
variable {K L : ℝ} {A : ℝ → H}

section
omit [CompleteSpace V] [CompleteSpace H]

structure Slow (δ K a b : ℝ) (A : ℝ → H) : Prop where
  smooth : ContDiff ℝ 1 A
  value : ∀ t ∈ Icc a b, δ * ‖A t‖ ≤ K
  rate : ∀ t ∈ Icc a b, δ^2 * ‖deriv A t‖ ≤ K

theorem Slow.mono (h : Slow δ K a b A) (hk : K ≤ L) : Slow δ L a b A :=
  ⟨h.smooth,fun t ht => (h.value t ht).trans hk,fun t ht => (h.rate t ht).trans hk⟩

theorem Slow.add {C : ℝ → H} (h : Slow δ K a b A) (g : Slow δ L a b C) (hδ : 0 ≤ δ) :
    Slow δ (K+L) a b (A+C) := by
  refine ⟨h.smooth.add g.smooth,fun t ht => ?_,fun t ht => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ).trans
      (by rw [mul_add]; exact add_le_add (h.value t ht) (g.value t ht))
  · rw [((h.smooth.differentiable (by norm_num) t).hasDerivAt.add
      (g.smooth.differentiable (by norm_num) t).hasDerivAt).deriv]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg δ)).trans
      (by rw [mul_add]; exact add_le_add (h.rate t ht) (g.rate t ht))

theorem Slow.neg (h : Slow δ K a b A) : Slow δ K a b (-A) := by
  refine ⟨h.smooth.neg,fun t ht => ?_,fun t ht => ?_⟩
  · simpa using h.value t ht
  · simpa using h.rate t ht

theorem Slow.sub {C : ℝ → H} (h : Slow δ K a b A) (g : Slow δ L a b C) (hδ : 0 ≤ δ) :
    Slow δ (K+L) a b (A-C) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hδ

private theorem tone_budget (hi : ∀ v, ‖i v‖ ≤ ‖v‖) (hδ : δ ∈ Ioc 0 1)
    {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ δ^2) {u q : H} (hu : δ*‖u‖ ≤ K)
    (hq : δ^2*‖q‖ ≤ K) :
    Budget i δ (2*K) (c • u) (s • u) (s • q + c • u) := by
  have hd := hδ.1
  have hk := (mul_nonneg hd.le (norm_nonneg _)).trans hu
  have hm : δ * ‖c • u‖ ≤ K := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc) hd.le).trans hu
  have hn : ‖s • q‖ ≤ K := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans hq
  refine ⟨by positivity,?_,by linarith,?_,fun v => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
      (by linarith only [mul_le_mul_of_nonneg_left hu hd.le, mul_nonneg hd.le hk])
  · have hl := (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans hn
    linarith only [mul_le_mul_of_nonneg_left (norm_add_le (s • q) (c • u)) hd.le,hl,hm]
  · rw [sub_add_cancel_right]
    apply (real_inner_le_norm _ _).trans
    rw [norm_neg,mul_comm]
    exact mul_le_mul (by linarith) (hi v) (norm_nonneg _) (by positivity)

theorem Slow.tone (h : Slow δ K a b A) (hi : ∀ v, ‖i v‖ ≤ ‖v‖)
    (hδ : δ ∈ Ioc 0 1) {c s : ℝ → ℝ} (hs : ContDiff ℝ 1 s)
    (hc : Continuous c) (hc' : ∀ t, |c t| ≤ 1)
    (hs' : ∀ t, |s t| ≤ δ^2) (he : ∀ t, HasDerivAt s (c t) t) :
    Primitive i δ (2*K) a b (fun t => c t • A t) := by
  refine ⟨(hc.smul h.smooth.continuous).continuousOn,_,hs.smul h.smooth,fun t ht => ?_⟩
  rw [((he t).smul (h.smooth.differentiable (by norm_num) t).hasDerivAt).deriv]
  exact tone_budget hi hδ (hc' t) (hs' t) (h.value t ht) (h.rate t ht)

theorem Slow.cos (h : Slow δ K a b A) (hi : ∀ v, ‖i v‖ ≤ ‖v‖)
    (hδ : δ ∈ Ioc 0 1) (hω : 1 ≤ δ^2 * ω) (θ : ℝ) :
    Primitive i δ (2*K) a b (fun t => Real.cos (ω*t+θ) • A t) := by
  have hw : 0 < ω := pos_of_mul_pos_right (zero_lt_one.trans_le hω) (sq_nonneg _)
  refine h.tone hi hδ (s := fun t => ω⁻¹ * Real.sin (ω*t+θ)) (by fun_prop)
    (by fun_prop) (fun _ => abs_cos_le_one _) (fun t => ?_) (fun t => ?_)
  · rw [abs_mul,abs_of_pos (inv_pos.mpr hw)]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hw.le) (abs_sin_le_one _)).trans
      ((inv_le_iff_one_le_mul₀ hw).mpr hω)
  · exact (((((hasDerivAt_id' t).const_mul ω).add_const θ).sin).const_mul ω⁻¹).congr_deriv
      (by field_simp)

theorem Slow.sin (h : Slow δ K a b A) (hi : ∀ v, ‖i v‖ ≤ ‖v‖)
    (hδ : δ ∈ Ioc 0 1) (hω : 1 ≤ δ^2 * ω) :
    Primitive i δ (2*K) a b (fun t => Real.sin (ω*t) • A t) := by
  simpa only [← sub_eq_add_neg,Real.cos_sub_pi_div_two] using h.cos hi hδ hω (-(π/2))

theorem Slow.cosine (h : Slow δ K a b A) (hi : ∀ v, ‖i v‖ ≤ ‖v‖)
    (hδ : δ ∈ Ioc 0 1) (hω : 1 ≤ δ^2 * ω) :
    Primitive i δ (2*K) a b (fun t => Real.cos (ω*t) • A t) := by
  simpa only [add_zero] using h.cos hi hδ hω 0

end

end NavierStokes.Harmonic
