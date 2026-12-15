module

public import NavierStokes.Remainder.SlowEnergy
public import NavierStokes.Remainder.Continuation

/-! # Evolution across the whole short interval -/

@[expose] public section

open Set MeasureTheory Filter
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {N : V →L[ℝ] H →L[ℝ] H}

theorem slow_existence (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Strong.Relative i N) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {B : ℝ → V →L[ℝ] H} {f : ℝ → H},
      0 < ε → C * ε < 1 → SlowBounds i B f ε L →
      ContinuousOn B (Icc 0 ε) → MemLp f 2 (timeMeasure 0 ε) →
      ∃ w d g, Evolution i N B 0 ε 0 f w d g ∧
        ∀ t ∈ Icc 0 ε, ‖w t‖^2 + ε⁻¹*‖i (w t)‖^2 ≤ C * ε := by
  obtain ⟨C,hC,h⟩ := slow_estimate hc hi hn L
  refine ⟨C,hC,?_⟩
  intro ε B f hε hs hb hB hf
  obtain ⟨w,d,g,hw⟩ := continue_of_bound hc hi hn hε.le hB hf
    (show ‖(0:V)‖ ≤ (1:ℝ) by simp) (fun _ ht _ _ _ hw => (h hε hs hb ht hw).1.le)
  refine ⟨w,d,g,hw,fun t ht => ?_⟩
  have ht' := hw.restrict le_rfl ht.1 ht.2
  rw [hw.initial] at ht'
  exact (h hε hs hb ht ht').2

end NavierStokes.Remainder
