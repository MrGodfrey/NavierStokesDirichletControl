module

public import NavierStokes.BoundaryDirection.MixedMomentum
public import NavierStokes.BoundaryLocal.StrongState
public import NavierStokes.BoundaryLocal.Jet
public import NavierStokes.Equations.Targets

/-! # Strong nonlinear step for a smooth normal wall control -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain

variable {d : ℕ}

structure NormalStep (D : Domain d) (G : Background d) (a h : ℝ)
    (x : D.VGraph) (K : Set (Point d)) (m : ℕ) (J T : ℝ) where
  z : ℝ → D.gradientGraph (Point d)
  e : D.Path
  p : ℝ → D.Bulk ℝ
  g : SpaceTime d → ℝ
  strong : StrongState D a (a+h) z e J
  nonlinear : Nonlinear D G a (a+h) z e p
  initial : z a = D.toH1Graph x
  div : ∀ t, D.DivFree (D.H1Embed (z t))
  control : InteriorControl K a (a+h) g
  jets : ∀ y, JetBound m g y J
  trace : ∀ t, ∃ r : D.Wall (Point d), D.HasTrace (D.H1Embed (z t)) r ∧
    ⇑r =ᵐ[D.surface] fun y => g (t,y) • D.normal y
  terminal : ∃ y, z (a+h) = D.toH1Graph y ∧ ‖y‖ ≤ T

def NormalStep.mono {D : Domain d} {G : Background d} {a h J T J' T' : ℝ}
    {x : D.VGraph} {K : Set (Point d)} {m : ℕ}
    (H : NormalStep D G a h x K m J T) (hj : J ≤ J') (ht : T ≤ T') :
    NormalStep D G a h x K m J' T' where
  z := H.z
  e := H.e
  p := H.p
  g := H.g
  strong := H.strong.mono hj
  nonlinear := H.nonlinear
  initial := H.initial
  div := H.div
  control := H.control
  jets y := (H.jets y).mono hj
  trace := H.trace
  terminal := H.terminal.imp fun _ hy => ⟨hy.1,hy.2.trans ht⟩

end NavierStokes.Linear.Boundary
