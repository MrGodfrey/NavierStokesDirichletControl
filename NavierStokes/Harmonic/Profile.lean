module

public import NavierStokes.Harmonic.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the two real response amplitudes

We use the static work estimate only on the undifferentiated profile.
The slow time derivatives are estimated in the ambient space. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ν M : ℝ} {P : ℝ → H →L[ℝ] H}


variable {K : ℝ} {A : ℝ → H}
open scoped ContDiff

structure Profile (i : V →L[ℝ] H) (δ K a b : ℝ) (A : ℝ → H) : Prop where
  smooth : ContDiff ℝ ∞ A
  nonneg : 0 ≤ K
  work : ∀ t ∈ Icc a b, Work i δ K (A t)
  speed : Slow δ K a b (deriv A)

namespace Profile

private theorem response (h : Profile i δ K a b A) (hδ : 0 < δ)
    (L : H →L[ℝ] V) (hl : ∀ u k, 0 ≤ k → Work i δ k u → δ*‖L u‖ ≤ 8*k) :
    Slow δ (8*K) a b (L ∘ A) := by
  refine ⟨(L.contDiff.comp (h.smooth.of_le (by simp))),fun t ht => hl _ _ h.nonneg (h.work t ht),
    fun t ht => ?_⟩
  have h₁ := hl (deriv A t) _ (norm_nonneg _) (work_of_norm hδ le_rfl)
  rw [(L.hasFDerivAt.comp_hasDerivAt t (h.smooth.differentiable (by simp) t).hasDerivAt).deriv]
  linarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,h.speed.value t ht]

theorem cosine_response (h : Profile i δ K a b A) (hδ : 0 < δ)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4) :
    Slow δ (8*K) a b (cosineV i ν ∘ A) :=
  h.response hδ _ fun _ _ hc hu => (hu.bounds hc hδ hν hl).2.2.1

theorem sine_response (h : Profile i δ K a b A) (hδ : 0 < δ)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4) :
    Slow δ (8*K) a b (sineV i ν ∘ A) :=
  h.response hδ _ fun _ _ hc hu => (hu.bounds hc hδ hν hl).2.2.2

theorem cosine_rate (h : Profile i δ K a b A) (hδ : 0 < δ)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4) :
    Slow δ (3*K) a b ((i ∘L cosineV i ν) ∘ deriv A) := by
  refine h.speed.map hδ.le _ (fun u => ?_) (by norm_num)
  rw [ContinuousLinearMap.comp_apply,cosine_mass]
  have hx := ((work_of_norm (i := i) hδ (le_refl ‖u‖)).bounds (norm_nonneg _) hδ hν hl).1
  linarith only [norm_sub_le u (cosine i ν u),hx]

theorem sine_rate (h : Profile i δ K a b A) (hδ : 0 < δ)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4) :
    Slow δ (3*K) a b ((i ∘L sineV i ν) ∘ deriv A) := by
  refine h.speed.map hδ.le _ (fun u => ?_) (by norm_num)
  rw [ContinuousLinearMap.comp_apply,sine_mass]
  have hx := ((work_of_norm (i := i) hδ (le_refl ‖u‖)).bounds (norm_nonneg _) hδ hν hl).2.1
  linarith only [norm_nonneg u,hx]

end Profile

end NavierStokes.Harmonic
