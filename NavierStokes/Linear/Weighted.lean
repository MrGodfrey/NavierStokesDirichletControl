module

public import NavierStokes.Linear.WeightedSpace

/-!
# Weighted high-order regularity of the adjoint

The coefficient threshold is chosen before the length, the initial
time and the adjoint data. The theorem does not assume an observation
inequality or compatibility conditions on the initial data.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Weighted

theorem Background.weighted {d : ℕ} [NeZero d] (B : Background d) (D : Domain d)
    (hd : d = 2 ∨ d = 3) (p q : ℝ) : B.Weighted D p q := by
  obtain ⟨M,_,hM⟩ := B.slab_bounds D p q
  obtain ⟨C,hC,hspace⟩ := spatial D B hd p q
  intro ε hε L hL
  obtain ⟨δ,hδ,hsmall,hle⟩ := choose_delta (constant_lower M) hC hε
  refine ⟨threshold (constant M) L δ,threshold_lower ..,?_⟩
  intro κ hκ a l ha hb hl y w e hw
  obtain ⟨J,hJ,hE⟩ := hspace a l ha hb y w e hw
  have hp := pair_of_solution D.massInclusion_compact D.massInclusion_injective
    ((B.onSlab a l).backward_smooth D) hw (hM a l ha hb)
  obtain ⟨hi,hh⟩ := hp.estimate (constant_lower M) hδ hsmall hκ hL hl
    (zero_le_one.trans hC) hJ.energy_cont hE
  refine ⟨J,hJ,hi,hh.trans (mul_le_mul_of_nonneg_right hle ?_)⟩
  exact mass_integral_nonneg (one_of_threshold hκ) L (fun t ht => (hp.base t ht).mass)

end NavierStokes.Linear
