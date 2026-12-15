module

public import NavierStokes.Observability.TerminalEstimate
public import NavierStokes.Linear.SmoothingSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform short-time observation and interior null control

On every subinterval of a fixed smooth background in dimensions two
and three, we observe the terminal mass from the ordinary space-time
integral on any nonempty interior open set. The resulting control cost
has exponent proportional to the inverse fourth power of the length.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear Domain Strong

variable [NeZero d] {S : Set (Point d)}

theorem observable_windows (B : Background d) (hd : d = 2 ∨ d = 3)
    (hS : D.IsInteriorControl S) (p b : ℝ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ L : ℝ, 8 ≤ L ∧ ∃ R : ℝ, 0 ≤ R ∧
      ObservableWindows D B S p b κ L R hS.2.1.measurableSet := by
  obtain ⟨κ,hκ,L,hL,C,hC,h⟩ := estimate B hd hS p b
  exact ⟨κ,hκ,L,hL,C / bound L 16,by unfold bound; positivity,h.observable hκ hL hC⟩

/-- No relation between the observation set and the velocity field is
required beyond the stated adjoint equation. -/
theorem terminal_observation (B : Background d) (hd : d = 2 ∨ d = 3)
    (hS : D.IsInteriorControl S) (p b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a l, p ≤ a → a+l ≤ b → l ∈ Ioc 0 1 →
      ∀ y w e, Linear.Solution (V := D.VGraph) (H := D.Velocity)
        D.massInclusion ((B.onSlab a l).backward D) 0 l y 0 w e →
      ‖D.massInclusion (w l)‖^2 ≤ Real.exp (C * (l^4)⁻¹) *
        ∫ t in Ioc 0 l, ∫ x in S, ‖D.massInclusion (w t) x‖^2 ∂D.bulk := by
  obtain ⟨κ,hκ,L,hL,R,hR,h⟩ := observable_windows B hd hS p b
  obtain ⟨M,_,hM⟩ := exists_drift_bound p b (B.backward_smooth D).continuous
  refine ⟨cost κ L (Real.exp (M^2)) R,?_,?_⟩
  · have := zero_le_one.trans hκ
    unfold cost loss bound
    positivity
  intro a l ha hb hl y w e hw
  have hm (t : ℝ) (ht : t ∈ Icc 0 l) : ‖(B.onSlab a l).backward D t‖ ≤ M :=
    hM.bound (reflect 0 l t + a) (by
      unfold reflect
      constructor <;> linarith only [ht.1,ht.2,ha,hb])
  have he := h a l ha hb hl M hm y w e hw
  simp only [mask_norm,linearCost,sq (Real.exp _),← Real.exp_add,add_halves] at he
  exact he

/-- The control is supported in the prescribed spatial set and in
the open middle window. It is uniform in the initial V datum. -/
theorem uniform_support (B : Background d) (hd : d = 2 ∨ d = 3)
    (hS : D.IsInteriorControl S) (p b : ℝ) :
    UniformSupport D B S p b := by
  obtain ⟨_,_,_,_,_,_,h⟩ := observable_windows B hd hS p b
  exact h.supported

end NavierStokes.Observability.Heat
