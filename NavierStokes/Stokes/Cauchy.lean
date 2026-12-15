module

public import NavierStokes.Stokes.Projection
import Mathlib.Tactic.Linarith

/-!
# Convergence in the form and time derivative norms
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b : ℝ}
    {x : ℕ → V} {f d : ℕ → ℝ → H} {w : ℕ → ℝ → V}

private theorem dist_bound {r s t ε : ℝ} (he : 0 < ε)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s < ε/2) (ht' : t < ε/2)
    (h : r^2 ≤ s^2 + t^2) : r < ε := by
  nlinarith only [h,he,hs,ht,hs',ht',mul_nonneg hs ht,
    mul_pos (sub_pos.mpr (show s+t < ε by linarith)) (show 0 < ε+(s+t) by linarith)]

theorem Approximation.cauchy (hab : a ≤ b)
    (h : ∀ n, Approximation i a b (x n) (f n) (w n) (d n))
    (hf : ∀ n, MemLp (f n) 2 (timeMeasure a b)) (hx : CauchySeq x)
    (hg : CauchySeq (fun n => (hf n).toLp _)) :
    UniformCauchySeqOn w atTop (Icc a b) ∧ CauchySeq (fun n => (h n).rate.toLp _) := by
  have ha (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∀ t ∈ Icc a b, dist (w m t) (w n t) < ε) ∧
      dist ((h m).rate.toLp _) ((h n).rate.toLp _) < ε := by
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hx _ (half_pos he)
    obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp hg _ (half_pos he)
    refine ⟨max K L,fun m hm n hn => ?_⟩
    have h₁ := hK m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h₂ := hL m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [dist_eq_norm] at h₁ h₂
    have hmn := (h m).sub (h n)
    have hfn := (hf m).sub (hf n)
    constructor
    · intro t ht
      rw [dist_eq_norm]
      apply dist_bound he (norm_nonneg _) (norm_nonneg _) h₁ h₂
      rw [← MemLp.toLp_sub]
      exact hmn.form_bound hfn ht
    · rw [dist_eq_norm]
      apply dist_bound he (norm_nonneg _) (norm_nonneg _) h₁ h₂
      rw [← MemLp.toLp_sub,← MemLp.toLp_sub]
      exact hmn.derivative_bound hfn hab
  constructor
  · apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := ha ε he
    exact ⟨N,fun m hm n hn => (hN m hm n hn).1⟩
  · apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := ha ε he
    exact ⟨N,fun m hm n hn => (hN m hm n hn).2⟩

omit [InnerProductSpace ℝ V] in
theorem uniform_limit [CompleteSpace V] (hu : UniformCauchySeqOn w atTop (Icc a b)) :
    ∃ u, TendstoUniformlyOn w u atTop (Icc a b) := by
  classical
  have h (t : ℝ) : ∃ v, t ∈ Icc a b → Tendsto (fun n => w n t) atTop (𝓝 v) := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (hu.cauchySeq ht)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun hm => (ht hm).elim⟩
  choose u h using h
  exact ⟨u,hu.tendstoUniformlyOn_of_tendsto h⟩

end NavierStokes.Stokes
