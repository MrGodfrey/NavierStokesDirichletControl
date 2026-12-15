module

public import NavierStokes.BoundaryLocal.TotalState
public import NavierStokes.Potential.MotionNeumannWall
public import NavierStokes.Spaces.AreaFlux

/-! # Divergence, pointwise wall data and the flux constraint for the corrected state -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {a h σ : ℝ} {w : ℝ → E.G.VGraph} {g : SpaceTime d → Point d}

theorem total_div (a h σ : ℝ) (w : ℝ → E.G.VGraph) (q : ℝ → D.VGraph) (t : ℝ) :
    D.DivFree (D.H1Embed (total E a h σ w q t)) := by
  rw [total_value]
  exact (D.solenoidal D.carrier).add_mem
    ((D.solenoidal D.carrier).smul_mem _
      (E.restrict_divFree (E.G.divFree_of_mem_H (E.G.VEmbed_mem (w t)).1)))
    (D.divFree_of_mem_H (D.VEmbed_mem (q t)).1)

theorem Wall.total_trace (hg : Wall E a h σ (E.G.massInclusion ∘ w) g)
    (q : ℝ → D.VGraph) (t : ℝ) :
    ∃ z : D.Wall (Point d), D.HasTrace (D.H1Embed (total E a h σ w q t)) z ∧
      ⇑z =ᵐ[D.surface] fun x => g (t,x) := by
  have hs : ContDiff ℝ ∞ (fun x => g (t,x)) :=
    hg.smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨z,hz,he⟩ := trace_of_closed_smooth hs.contDiffOn (hg.bulk t)
  refine ⟨z,?_,he⟩
  rw [total_value]
  have ht := hz.add (D.VEmbed_mem (q t)).2.zero_trace
  rw [add_zero] at ht
  exact ht

theorem Wall.flux (hg : Wall E a h σ (E.G.massInclusion ∘ w) g) (t : ℝ) :
    ∫ x, ⟪g (t,x),D.normal x⟫ ∂D.surface = 0 := by
  obtain ⟨z,hz,he⟩ := hg.total_trace E 0 t
  refine (integral_congr_ae ?_).trans (hz.flux_zero (total_div E _ _ _ _ _ _))
  filter_upwards [he] with x hx
  rw [hx]

end NavierStokes.Linear.Boundary
