module

public import NavierStokes.Harmonic.Sinusoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Error bound for a single projected fast mode -/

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
variable {K ν : ℝ} {A P H₀ : ℝ → H}

def cost (M : ℝ) := 4 + factor M * (14 + 64*M)

theorem cost_nonneg (hm : 0 ≤ M) : 0 ≤ cost M := by
  have := factor_pos M
  unfold cost
  positivity

theorem Profile.residual_bound (h : Profile i δ K a b A) (hd : δ ∈ Ioc 0 1)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4) (hm : ∀ v, ‖i v‖ ≤ ‖v‖)
    (hp : Slow δ K a b P) (hb : Drift a b M B) :
    Primitive i δ ((14 + 64*M)*K) a b (residual i ν A P B) := by
  have hc := ((hp.add (hb.slow hd (h.cosine_response hd.1 hν hl)) hd.1.le).sub
    (h.cosine_rate hd.1 hν hl) hd.1.le).cosine hm hd hν
  have hs := ((h.sine_rate hd.1 hν hl).sub
    (hb.slow hd (h.sine_response hd.1 hν hl)) hd.1.le).sin hm hd hν
  exact (hc.add hs hd.1.le).mono hd.1.le (by linarith)

theorem Profile.trial_bound (h : Profile i δ K a b A) (hd : 0 < δ)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4) (ht : t ∈ Icc a b) :
    ‖i (response i ν A t)-cos (ν*t) • A t‖ ≤ 4*K := by
  have hh := (h.work t ht).bounds h.nonneg hd hν hl
  have he : i (response i ν A t)-cos (ν*t) • A t =
      -(cos (ν*t) • cosine i ν (A t) + sin (ν*t) • sine i ν (A t)) := by
    rw [response,map_sub,map_smul,map_smul,cosine_mass,sine_mass,smul_sub]
    abel
  rw [he,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans hh.1)
    ((mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans hh.2.1)).trans_eq ?_
  ring

theorem Setting.single (s : Setting i B a b M) (hd : δ ∈ Ioc 0 1) (hs : δ*M ≤ 1/4)
    (hν : 1 ≤ δ^2 * ν) (hl : δ^2 * ν ≤ 4)
    (h : Profile i δ K a b A) (hp : Slow δ K a b P) (ha : A a = 0)
    (he : ∀ t ∈ Icc a b, ∀ z, ⟪i z,A t⟫ = ⟪i z,H₀ t⟫) :
    Close i B a b 0 (forcing ν P H₀) (fun t => cos (ν*t) • A t) (cost M*K) := by
  have hm := zero_le_one.trans s.drift.one
  have hk := h.nonneg
  refine (s.trial hd hs (h.residual_bound hd hν hl s.mass hp s.drift)
    (by positivity) (response_solution i ν A P H₀ (h.smooth.of_le (by simp)) ha he)
    (fun _ ht => h.trial_bound hd.1 hν hl ht)).mono ?_
  unfold cost
  exact le_of_eq (by ring)

end NavierStokes.Harmonic
