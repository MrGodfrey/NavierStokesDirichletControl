module

public import NavierStokes.BoundaryDirection.WaveGoal
public import NavierStokes.BoundaryDirection.TestingPath
public import NavierStokes.BoundaryDirection.LinearBody
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The oscillatory trajectory and its two forces. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open BoundaryDirection Pressure NormalWave
open Remainder (bodyJet bodyJet_fst bodyJet_rep)

variable {σ B T L₀ : ℝ} {k m : ℕ} {J : Set (Point d)}
    {x : D.VGraph} {U v err : SpaceTime d → Point d}
    (H : WaveStep D J a h σ k m B δ U v err)

def trialField : Background d := ⟨H.E,H.smooth⟩

def trialBody := bodyJet D (trialField H)

def trialRate := bodyRate D (trialField H)

def trialOne : D.Path := fun t => H.oscillation.path t (t/δ^2)

def trialTwo : D.Path := bodySlice D H.higher.continuous

end NavierStokes.Linear.Boundary
