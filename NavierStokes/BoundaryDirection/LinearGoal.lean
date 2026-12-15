module

public import NavierStokes.BoundaryLocal.Step
public import NavierStokes.BoundaryDirection.TraceCorrection

/-!
# The corrected linear trajectory on a shrinking time interval

The rate, derivative and trace data belong to the original domain. The last interval is a homogeneous solution in the zero-trace space.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Linear Domain Linear.Boundary NormalWave

structure LinearStep (D : Domain d) (B : Background d) (a h σ : ℝ) (x : D.VGraph)
    (G err : SpaceTime d → Point d) (k : ℕ) (S T L : ℝ) where
  u : ℝ → D.gradientGraph (Point d)
  e : D.Path
  U : SpaceTime d → Point d
  initial : u a = D.toH1Graph x
  state : StrongState D a (a+h) u e S
  div : ∀ t, D.DivFree (D.H1Embed (u t))
  pressure : ∃ p : ℝ → D.Bulk ℝ, MemLp p 2 (timeMeasure a (a+h)) ∧
    ∀ᵐ t ∂timeMeasure a (a+h), MomentumAt D B t (u t).val (e t) (p t) 0
  trace : ∀ t, ∃ z : D.Wall (Point d), D.HasTrace (D.H1Embed (u t)) z ∧
    ⇑z =ᵐ[D.surface] fun y => G (t,y) + err (t,y)
  terminal : ∀ t ∈ Icc (a+29*h/32) (a+h),
    D.H1Embed (u t) ∈ D.V ∧ ‖D.H1Embed (u t)‖ ≤ T
  tail : ∃ w : ℝ → D.VGraph, ∃ s : D.Path, Solution D.massInclusion (B.forward D)
      (a+29*h/32) (a+h) (w (a+29*h/32)) 0 w s ∧
    ∀ t ∈ Icc (a+29*h/32) (a+h), u t = D.toH1Graph (w t)
  smooth : ContDiff ℝ ∞ U
  values : ∀ t ∈ Icc (a+σ/2) (a+29*h/32), ⇑(D.H1Embed (u t)) =ᵐ[D.bulk] sectionAt U t
  jets : ∀ t ∈ Icc (a+σ/2) (a+29*h/32), ∀ y ∈ closure D.carrier, JetBound k U (t,y) L

end NavierStokes.BoundaryDirection
