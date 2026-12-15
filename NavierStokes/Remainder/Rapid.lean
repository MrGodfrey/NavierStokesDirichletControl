module

public import NavierStokes.Remainder.Bounded
public import NavierStokes.Remainder.CorrectionSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical bounds for rapid corrections in the interior and on the wall

The multiplier is a primitive of the entire fast gradient. Its symmetric
part will be taken only after lifting to a bounded operator on L².
The scale δ is the square root of the layer width in the boundary case. -/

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

structure Rapid (D : Domain d) (U : ℝ → Point d → Point d)
    {L : NavierStokes.Force d} (hr : Continuous L) (a b δ M κ : ℝ) : Prop where
  speed : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, δ * ‖U t x‖ ≤ M
  gradient : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, δ * D.wallDist x * ‖fderiv ℝ (U t) x‖ ≤ M
  source : ∀ t ∈ Ioo a b, δ * ‖bodySlice D hr t‖ ≤ M
  weighted : ∀ t ∈ Ioo a b, lpNorm (fun x => D.wallDist x • L (t,x)) 2 D.bulk ≤ M*δ
  oscillation : ∃ P : ℝ → Point d → SpatialEnd d, ContDiff ℝ ∞ P.uncurry ∧
    (∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖P t x‖ ≤ M) ∧
    ∀ t ∈ Ioo a b, ∃ A : Point d → SpatialEnd d, Continuous A ∧
      ∀ x ∈ D.carrier, ‖A x‖ ≤ M ∧
        ‖deriv (fun s => P s x) t - (δ^2)⁻¹ • A x‖ ≤ M ∧
        D.wallDist x^2 * ‖fderiv ℝ (U t) x - δ⁻¹ • A x‖ ≤ M * D.wallDist x^2 + κ

end NavierStokes.Remainder
