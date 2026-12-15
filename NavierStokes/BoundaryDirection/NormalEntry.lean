module

public import NavierStokes.BoundaryDirection.FixedTransfer
public import NavierStokes.BoundaryDirection.WaveBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximate controllability by a scalar normal drive -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Remainder Linear Linear.Boundary.Entry Strong NormalWave Real

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {a b s t δ ε B M C κ : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {Y P : Pair d} {k n : ℕ} {H : Family S W Y.U.uncurry k B ε}
  {y : D.VGraph}

/-- Smooth arcs with a positive margin suffice, since the starting time
may be selected after a free prefix on the enlarged domain. -/
theorem Patch.margin_transfer (S : Patch T z Γ) {Γ' : Set (Point d)}
    (hd : d = 2 ∨ d = 3) (hΓ : Γ ⊆ Γ') : MarginTransfer D Γ' Γ S.inner := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> decide⟩
  intro a b Y x
  exact S.fixed_transfer (fun M => Blocks.wave_bounds T bandTone 0 M) hd hΓ
end NavierStokes.BoundaryDirection
