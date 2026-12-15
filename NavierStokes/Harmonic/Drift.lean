module

public import NavierStokes.Harmonic.Tone
public import NavierStokes.Strong.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First-order coefficients and the scaled amplitude class -/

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


variable {K : ℝ} {A : ℝ → V}

structure Drift (a b M : ℝ) (B : ℝ → V →L[ℝ] H) : Prop where
  smooth : ContDiff ℝ 1 B
  one : 1 ≤ M
  value : ∀ t ∈ Icc a b, ‖B t‖ ≤ M
  rate : ∀ t ∈ Icc a b, ‖deriv B t‖ ≤ M

omit [CompleteSpace V] [CompleteSpace H]

namespace Drift

theorem exists_bound (h : ContDiff ℝ 1 B) (a b : ℝ) : ∃ M, Drift a b M B := by
  obtain ⟨M,hM⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨N,hN⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn
    (h.continuous_deriv (by norm_num)).continuousOn
  exact ⟨max 1 (max M N),h,le_max_left _ _,fun t ht =>
    (hM t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun t ht => (hN t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem restrict (h : Drift a b M B) (ha : a ≤ s) (hb : t ≤ b) : Drift s t M B :=
  ⟨h.smooth,h.one,fun r hr => h.value r (Icc_subset_Icc ha hb hr),
    fun r hr => h.rate r (Icc_subset_Icc ha hb hr)⟩

theorem bounded (h : Drift a b M B) : Strong.BoundedDrift B a b M :=
  ⟨h.smooth.continuous.continuousOn,h.value⟩

theorem slow (h : Drift a b M B) (hδ : δ ∈ Ioc 0 1)
    (ha : Slow δ K a b A) : Slow δ (2*M*K) a b (fun t => B t (A t)) := by
  have hm := zero_le_one.trans h.one
  have hd := hδ.1
  refine ⟨h.smooth.clm_apply ha.smooth,fun t ht => ?_,fun t ht => ?_⟩
  · have hx := (B t).le_opNorm (A t) |>.trans
      (mul_le_mul_of_nonneg_right (h.value t ht) (norm_nonneg _))
    have hk := (mul_nonneg hd.le (norm_nonneg _)).trans (ha.value t ht)
    linarith only [mul_le_mul_of_nonneg_left hx hd.le,
      mul_le_mul_of_nonneg_left (ha.value t ht) hm,mul_nonneg hm hk]
  · rw [((h.smooth.differentiable (by norm_num) t).hasDerivAt.clm_apply
        (ha.smooth.differentiable (by norm_num) t).hasDerivAt).deriv]
    have h₀ := (mul_le_of_le_one_left (show 0 ≤ δ*‖A t‖ by positivity) hδ.2).trans (ha.value t ht)
    have h₁ := (deriv B t).le_opNorm (A t) |>.trans
      (mul_le_mul_of_nonneg_right (h.rate t ht) (norm_nonneg _))
    have h₂ := (B t).le_opNorm (deriv A t) |>.trans
      (mul_le_mul_of_nonneg_right (h.value t ht) (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (sq_nonneg δ),
      mul_le_mul_of_nonneg_left (ha.rate t ht) hm,mul_le_mul_of_nonneg_left h₀ hm]

end Drift

theorem Slow.map (ha : Slow δ K a b A) (hδ : 0 ≤ δ) (L : V →L[ℝ] H)
    (hL : ∀ v, ‖L v‖ ≤ M*‖v‖) (hM : 0 ≤ M) :
    Slow δ (M*K) a b (L ∘ A) := by
  refine ⟨L.contDiff.comp ha.smooth,fun t ht => ?_,fun t ht => ?_⟩
  · rw [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left (hL (A t)) hδ,
      mul_le_mul_of_nonneg_left (ha.value t ht) hM]
  · rw [(L.hasFDerivAt.comp_hasDerivAt t
      (ha.smooth.differentiable (by norm_num) t).hasDerivAt).deriv]
    linarith only [mul_le_mul_of_nonneg_left (hL (deriv A t)) (sq_nonneg δ),
      mul_le_mul_of_nonneg_left (ha.rate t ht) hM]

end NavierStokes.Harmonic
