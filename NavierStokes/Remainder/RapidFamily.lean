module

public import NavierStokes.Remainder.Rapid
public import NavierStokes.Potential.MotionSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical approximation required from the layer construction

The small strain coefficient is fixed before choosing the slip family.
For a fixed slow solution, all other constants and the duration of the
final regular interval can depend on that solution. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Domain

open Remainder Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


def RapidFamily (D : Domain d) (Q : Set (Point d)) (ε s M κ : ℝ) (x y : D.VGraph) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (U : ℝ → Point d → Point d) (p : ℝ → Point d → ℝ) (F L : NavierStokes.Force d),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo 0 ε ×ˢ Q ∧
      ∃ hr : Continuous L,
      ContDiff ℝ ∞ U.uncurry ∧ (∀ t ∈ Icc 0 ε, ContDiff ℝ ∞ (p t)) ∧
      (∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier, Piola.div (U t) z = 0) ∧
      (∀ t ∈ Icc 0 ε, ∀ z ∈ frontier D.carrier, U t z = 0) ∧
      (∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier, D.pointNS U p t z = F (t,z) + L (t,z)) ∧
      Rapid D U hr 0 ε δ M κ ∧
      (∀ t ∈ Ioo s ε, ∀ z ∈ D.carrier, L (t,z) = 0 ∧ ‖U t z‖ ≤ M ∧
        D.wallDist z * ‖fderiv ℝ (U t) z‖ ≤ M) ∧
      (⇑(D.VEmbed x) =ᵐ[D.bulk] U 0) ∧ (⇑(D.VEmbed y) =ᵐ[D.bulk] U ε)

def BuildsLayers (D : Domain d) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ κ' : ℝ, 0 < κ' ∧
    ∀ {B Q : Set (Point d)} {ε : ℝ} {x y : D.VGraph},
    D.IsInteriorControl B → closure B ⊆ Q → D.IsInteriorControl Q → 0 < ε →
    ∀ S : D.SlowFlow B Q ε κ', (S.U 0 =ᵐ[D.bulk] D.VEmbed x) →
      (S.U ε =ᵐ[D.bulk] D.VEmbed y) →
      ∃ s ∈ Ico 0 ε, ∃ M : ℝ, 0 ≤ M ∧ D.RapidFamily Q ε s M κ x y

end NavierStokes.Domain
