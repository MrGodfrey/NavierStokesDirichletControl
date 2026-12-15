module

public import NavierStokes.Remainder.SlowOrders

/-! # Interior smoothness under an arbitrary smooth body force -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Strong

open Domain Linear Pressure

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity} {F : SpaceTime d → Point d}
    {v : ℝ → D.VGraph} {r g : D.Path}

def still (d : ℕ) : Background d := ⟨0,contDiff_const⟩

theorem still_solenoidal (D : Domain d) (t : ℝ) :
    D.SmoothSolenoidal ((still d).slice t) := by
  refine ⟨contDiffOn_const,fun x _ => ?_⟩
  simp [still,Background.slice]

theorem still_forward [NeZero d] (D : Domain d) :
    (still d).forward D = fun _ => D.massInclusion := by
  funext t
  apply ContinuousLinearMap.ext
  intro z
  apply Lp.ext
  filter_upwards [(still d).forward_vector (still_solenoidal D t) z] with x hx
  simpa [show (still d).slice t = (fun _ => 0) from rfl,massInclusion] using hx

theorem Solution.body_load [NeZero d]
    (hr : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) {hF : ContDiff ℝ ∞ F}
    (h : Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion N a b x
      (bodySlice D hF.continuous) v r g) :
    ∃ l, Remainder.SmoothLoad D (still d) a b (bodySlice D hF.continuous) v l := by
  have hh := Remainder.Evolution.of_solution h
  rw [← still_forward D] at hh
  exact hh.smooth_load (hF := hF) hr ha (fun t _ => still_solenoidal D t)

theorem Solution.body_smooth (hd : d = 2 ∨ d = 3)
    (hr : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) {hF : ContDiff ℝ ∞ F}
    (h : Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion N a b x
      (bodySlice D hF.continuous) v r g) :
    ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨l,hl⟩ := h.body_load (hF := hF) hr ha
  exact (hl.orders (hF := hF) hd).1

end NavierStokes.Strong
