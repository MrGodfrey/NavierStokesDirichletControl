module

public import NavierStokes.Energy.PhysicalSequence
public import NavierStokes.Spaces.ConvectionDual
import Mathlib.Tactic.Ring

/-!
# An additional force depending on the velocity in L⁴

The time-dependent operator B acts on a velocity in L⁴ and returns a V'
load. At each stage the resulting path is a genuine solution of the
original Galerkin equations with the sum of the external and drift
loads. This formulation will allow the two loads to be passed through
the same compactness argument.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain
open Energy.Galerkin

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  {a b : ℝ}

abbrev Drift := D.VelocityFour →L[ℝ] D.VDual

def driftForce (B : ℝ → D.Drift) (g : ℝ → D.VDual) (v : ℝ → D.VGraph) (t : ℝ) :
    D.VDual := g t + B t (D.VEmbedFour hd (v t))

end NavierStokes.Domain
