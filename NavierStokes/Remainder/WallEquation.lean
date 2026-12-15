module

public import NavierStokes.Remainder.WallData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normal boundary conditions of a continuous full-graph trajectory -/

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
    {c : ℝ → D.Wall ℝ} {x : D.Velocity}

def totalVelocity (D : Domain d) (G : Background d) (w : ℝ → D.VGraph) : D.Path :=
  bodySlice D G.smooth.continuous + D.VEmbed ∘ w

omit [NeZero d] in
theorem totalJet_time (G : Background d) (hw : ContinuousOn w (Icc a b)) :
    MemLp (totalJet D G w) 2 (timeMeasure a b) :=
  (Energy.Galerkin.continuous_memLp_two (totalJet_continuous hw G)).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

set_option maxHeartbeats 450000 in
theorem normal_of_momentum (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, D.SmoothSolenoidal (G.slice t))
    (hw : ContinuousOn w (Icc a b))
    (hs : D.wallSupport g ⊆ Ioo a b ×ˢ Γ)
    (hb : ∀ t ∈ Icc a b, ∀ y ∈ frontier D.carrier, G.slice t y = g (t,y) • D.normal y)
    (he : ∀ t : ℝ, ⇑(c t) =ᵐ[D.surface] fun y => g (t,y))
    (hx : totalVelocity D G w a = x)
    (hp : ∃ p : D.Pressure a b, Momentum (totalVelocity D G w) 0 p) :
    D.NormalControlled Γ x c (totalVelocity D G w) a b := by
  have hu : ContinuousOn (totalVelocity D G w) (Icc a b) :=
    (bodySlice_continuous D G.smooth.continuous).continuousOn.add
      (D.VEmbed.continuous.comp_continuousOn hw)
  have hm := totalJet_time G hw
  have ht := graph_timeH1 hm
  have hv : (fun t => (totalJet D G w t).val.fst) = totalVelocity D G w :=
    funext (totalJet_fst D G w)
  have hn (t) (ht : t ∈ Icc a b) := totalJet_trace w (hb t ht) (he t)
  have hf (t) (ht : t ∈ Icc a b) := totalJet_divFree (h t ht) w
  have ho := wall_data_off hs he
  have ha (t) (ht : t ∈ Icc a b) : totalVelocity D G w t ∈ D.VGamma Γ := by
    rw [← hv]
    exact ⟨hf t ht,_,hn t ht,(ho t).normalWall⟩
  refine ⟨⟨hx,hu a (left_mem_Icc.mpr hab),
    fun y => hu.inner continuousOn_const,fun t ht => subset_closure (ha t ht),?_,?_,hp⟩,
    scalar_trace_regular hm hn,ae_of_all _ ho,?_,?_⟩
  · rw [← hv]
    exact ⟨_,ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ha _ (Ioo_subset_Icc_self ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact normalWall_flux (hf _ (Ioo_subset_Icc_self ht)) (hn _ (Ioo_subset_Icc_self ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← hv]
    exact ⟨_,hn _ (Ioo_subset_Icc_self ht),D.normalWall_ae _⟩

end NavierStokes.Remainder
