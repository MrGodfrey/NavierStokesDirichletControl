module

public import NavierStokes.Remainder.BodyJet
public import NavierStokes.Control.MixedWall
public import NavierStokes.Equations.Targets
public import NavierStokes.Control.RampWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar control with the prescribed wall values and the full trace-space norm -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

variable [NeZero d] {Γ : Set (Point d)} {g : SpaceTime d → ℝ} {w : ℝ → D.VGraph}
    {c : ℝ → D.Wall ℝ}

theorem wall_data (D : Domain d) (hg : Continuous g) :
    ∃ c : ℝ → D.Wall ℝ, ∀ t : ℝ, ⇑(c t) =ᵐ[D.surface] fun y => g (t,y) := by
  have hm (t : ℝ) : MemLp (fun y => g (t,y)) 2 D.surface := by
    have hc : Continuous (fun y => g (t,y)) := hg.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M,hM⟩ := D.compact_boundary.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M (D.ae_boundary.mono hM)
  exact ⟨fun t => (hm t).toLp _,fun t => (hm t).coeFn_toLp⟩

omit [NeZero d] in
theorem wall_data_off (hs : D.wallSupport g ⊆ Ioo a b ×ˢ Γ)
    (he : ∀ t : ℝ, ⇑(c t) =ᵐ[D.surface] fun y => g (t,y)) (t : ℝ) :
    D.OffPatchZero Γ (c t) := by
  filter_upwards [he t,D.ae_boundary] with y hy hm ho
  rw [hy]
  by_contra hh
  exact ho (hs (show (t,y) ∈ D.wallSupport g from subset_closure ⟨hm,hh⟩)).2

theorem totalJet_trace (w : ℝ → D.VGraph)
    (hw : ∀ y ∈ frontier D.carrier, G.slice t y = g (t,y) • D.normal y)
    (he : ⇑(c t) =ᵐ[D.surface] fun y => g (t,y)) :
    D.HasTrace (totalJet D G w t).val.fst (D.normalWall (c t)) := by
  have hu := bodySlice_ae D G.smooth.continuous t
  obtain ⟨l,hl,hl'⟩ := trace_of_closed_smooth (G.slice_smooth t).contDiffOn hu.symm
  have h : l = D.normalWall (c t) := by
    apply Lp.ext
    refine hl'.trans (EventuallyEq.trans ?_ (D.normalWall_ae _).symm)
    filter_upwards [he,D.ae_boundary] with y hy hm
    rw [hw y hm,hy]
  rw [totalJet_fst,← h]
  simpa only [add_zero] using hl.add (D.VEmbed_mem (w t)).2.zero_trace

theorem scalar_trace_regular {j : ℝ → D.gradientGraph (Point d)}
    (hj : MemLp j 2 (timeMeasure a b))
    (h : ∀ t ∈ Icc a b, D.HasTrace (j t).val.fst (D.normalWall (c t))) :
    D.TimeTraceHalf c a b := by
  have hm := D.normalComponent.comp_memLp' hj
  have hd : ∀ᵐ t ∂timeMeasure a b, D.traceMap ℝ (D.normalComponent (j t)) = c t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [D.normalComponent_trace,(hasTrace_iff_traceMap _).mp (h t (Ioo_subset_Icc_self ht)),
      D.component_normalWall]
  refine ⟨((D.traceMap ℝ).comp_memLp' hm).ae_eq hd,_,_,graph_timeH1 hm,?_⟩
  filter_upwards [hd] with t ht
  rw [← ht]
  exact hasTrace_traceMap _

end NavierStokes.Remainder
