module

public import NavierStokes.Control.StrongFixed
public import NavierStokes.Control.StrongShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous dependence along a fixed strong trajectory

A compact time interval needs only finitely many short steps. A single
radius for these steps is obtained from the maximum velocity, the full
forcing and the actual Stokes load of the reference trajectory.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Strong

open Stokes Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t r ε : ℝ} {x y : V}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem restricted_norm (hf : MemLp f 2 (timeMeasure a b)) (ha : a ≤ s)
    (hb : t ≤ b) : ‖(hf.mono_measure (timeMeasure_mono ha hb)).toLp f‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (timeMeasure_mono ha hb))

theorem Solution.stability_window (hw : Solution i N a b x f w d g)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hn : Relative i N)
    (hf : MemLp f 2 (timeMeasure a b)) :
    ∃ T : ℝ, 0 < T ∧ ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → t-s < T →
      ∀ y, ‖y-w s‖ ≤ 1 → ∃ u v p, Solution i N s t y f u v p ∧
        ∀ r ∈ Icc s t, ‖u r-w r‖ ≤ 4*‖y-w s‖ := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuous
  let h := hw.rate.add hw.elliptic
  let R := max (K+1) (max ‖h.toLp _‖ ‖hf.toLp _‖)
  have hR : 0 ≤ R := (norm_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨T,hT,ht⟩ := hn.small_time hR
  refine ⟨T,hT,?_⟩
  intro s t ha hst hb hlen y hy
  have hr := ((Evolution.of_solution hw).restrict ha hst hb).to_solution
  obtain ⟨A⟩ := response_exists (linearFlow hc hi hst) N
  have hu := hK s ⟨ha,hst.trans hb⟩
  refine hr.stable_step hc hi hst (hf.mono_measure (timeMeasure_mono ha hb)) A (ht A hlen)
    (le_trans (by linarith only [hu]) (le_max_left (K+1) _)) ?_ ?_ ?_
  · exact (restricted_norm h ha hb).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (restricted_norm hf ha hb).trans ((le_max_right _ _).trans (le_max_right _ _))
  · apply le_trans _ (le_max_left (K+1) _)
    linarith only [hu,hy,norm_sub_norm_le y (w s)]

/-- For a fixed force, a small perturbation of the initial value admits
a strong trajectory on the whole given interval, uniformly close in V. -/
theorem Solution.stable_initial (hw : Solution i N a b x f w d g)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hn : Relative i N)
    (hab : a ≤ b) (hf : MemLp f 2 (timeMeasure a b)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, ‖y-x‖ < δ →
      ∃ u v p, Solution i N a b y f u v p ∧
        ∀ r ∈ Icc a b, ‖u r-w r‖ < ε := by
  obtain ⟨T,hT,step⟩ := hw.stability_window hc hi hn hf
  have H (n : ℕ) (t : ℝ) (h : t ∈ Icc a b) (hs : t-a ≤ n*(T/2))
      (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ y, ‖y-x‖ < δ →
        ∃ u v p, Solution i N a t y f u v p ∧
          ∀ r ∈ Icc a t, ‖u r-w r‖ < ε := by
    induction n generalizing t ε with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hs
      refine ⟨min 1 (ε/4),by positivity,fun y hy => ?_⟩
      rw [← hw.initial] at hy
      obtain ⟨u,v,p,hu,he⟩ := step a t le_rfl h.1 h.2 (hs.trans_lt hT) y
        (lt_min_iff.mp hy).1.le
      exact ⟨u,v,p,hu,fun r hr => (he r hr).trans_lt
        (by linarith only [(lt_min_iff.mp hy).2])⟩
    | succ n ih =>
      let s := max a (t-T/2)
      have h₁ : a ≤ s := le_max_left ..
      have h₂ : s ≤ t := max_le h.1 (sub_le_self _ (by positivity))
      have h₃ : s ∈ Icc a b := ⟨h₁,h₂.trans h.2⟩
      have h₄ : s-a ≤ n*(T/2) := by
        rw [sub_le_iff_le_add]
        apply max_le
        · exact le_add_of_nonneg_left (by positivity)
        · rw [Nat.cast_succ,add_mul] at hs
          linarith only [hs]
      obtain ⟨δ,hδ,hstep⟩ := ih s h₃ h₄ (min 1 (ε/4)) (by positivity)
      refine ⟨δ,hδ,fun y hy => ?_⟩
      obtain ⟨u,v,p,hu,he⟩ := hstep y hy
      have hm := lt_min_iff.mp (he s (right_mem_Icc.mpr h₁))
      have hlen : t-s < T := by linarith only [hT,show t-T/2 ≤ s from le_max_right ..]
      obtain ⟨z,k,q,hz,hd⟩ := step s t h₁ h₂ h.2 hlen (u s) hm.1.le
      refine ⟨_,_,_,hu.append hz h₁ h₂,fun r hr => ?_⟩
      rcases le_or_gt r s with hr'|hr'
      · rw [joinPath_left hr']
        exact (lt_min_iff.mp (he r ⟨hr.1,hr'⟩)).2.trans (by linarith)
      · rw [joinPath_right hr']
        exact (hd r ⟨hr'.le,hr.2⟩).trans_lt (by linarith only [hm.2])
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(T/2))
  exact H n b (right_mem_Icc.mpr hab) ((div_lt_iff₀ (by positivity)).mp hn).le ε hε

end NavierStokes.Strong
