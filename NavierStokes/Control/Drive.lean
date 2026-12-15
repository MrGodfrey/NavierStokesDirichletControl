module

public import NavierStokes.Control.ShortTime
public import NavierStokes.Strong.Body
public import NavierStokes.Remainder.Evolution

/-!
# Short-time steering by a compact smooth vector force

The preparation condition records a preceding free strong arc. At its
right endpoint it can be continued freely for a short time.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)
    (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)

def Prepared (x : D.VGraph) : Prop :=
  ∃ s t : ℝ, s < t ∧ ∃ y w r g, Strong.Solution (V := D.VGraph) (H := D.Velocity)
    D.VEmbed N s t y 0 w r g ∧ w t = x

def Drive (Q : Set (Point d)) (T : ℝ) (x y : D.VGraph) : Prop :=
  ∃ F : NavierStokes.Force d, ∃ hf : ContDiff ℝ ∞ F,
    HasCompactSupport F ∧ tsupport F ⊆ Ioo 0 T ×ˢ Q ∧
      ∃ w r g, Strong.Solution (V := D.VGraph) (H := D.Velocity)
        D.VEmbed N 0 T x (Pressure.bodySlice D hf.continuous) w r g ∧ w T = y

/-- The short-time input of Proposition 2.1, with the region fixed. -/
def ShortDrive (Q : Set (Point d)) : Prop :=
  ∀ x : D.VGraph, D.Prepared N x → ∀ y : D.VGraph, Control.ShortApprox (D.Drive N Q) x y


end NavierStokes.Domain
