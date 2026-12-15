module

public import NavierStokes.Strong.Build
public import NavierStokes.Stokes.Maximal

/-! # The two continuous linear maps for the compact Hilbert embedding -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

theorem maximalBound (hc : IsCompactOperator i) (hi : Function.Injective i) (hab : a ≤ b) :
    MaximalBound i a b := by
  intro z w d h
  constructor
  · intro t ht
    have hb := h.form_bound hc hi (Lp.memLp z.2) ht
    rwa [toLp_self] at hb
  · have hb := h.derivative_bound hc hi (Lp.memLp z.2) hab
    rwa [show h.rate.toLp _ = d from toLp_self d,toLp_self] at hb

def linearFlow (hc : IsCompactOperator i) (hi : Function.Injective i) (hab : a ≤ b) :
    LinearFlow i a b := Classical.choice (build_flow hc hi hab (maximalBound hc hi hab))

end NavierStokes.Strong
