module

public import NavierStokes.BoundaryDirection.Quantitative
public import NavierStokes.NormalWave.Symbol

/-! # Normal synthesis for fixed and shrinking arcs -/

@[expose] public section

open Set
open scoped ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection.Patch

open Linear Linear.Boundary Linear.Boundary.Entry

variable {d : ℕ} [NeZero d] {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)] (S : Patch T z Γ) {a b : ℝ} {Y : Pair d}

theorem symbols (k : ℕ) : S.Symbols k :=
  fun m => NormalWave.mode_exists T S.wall S.neighborhood S.bounded (S.valid_all m)
    (orient_unit m) k

theorem synthesis_fixed (hY : SmoothArc D S.inner a b Y) (k : ℕ) :
    ∃ W : Window a b, S.Localized W Y.U.uncurry ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ M : ℝ, Nonempty (Family S W Y.U.uncurry k M ε) := by
  obtain ⟨W,hW⟩ := S.localize_arc hY
  exact ⟨W,hW,fun _ hε he => S.fixed (S.symbols k) W Y.smooth hW hε he⟩

theorem synthesis_step (k : ℕ) (N : ℕ → ℕ) (p q : ℝ) :
    ∃ (L : ℝ) (l j : ℕ), 1 ≤ L ∧ ∀ {a h σ r R : ℝ} {K : Set (Point d)}
      {B : Background d} {x : D.VGraph} {u : ℝ → D.gradientGraph (Point d)}
      {e : D.Path} {G : SpaceTime d → Point d},
      Step D B K a h σ x u e G (R*r) N → K ⊆ S.inner → p ≤ a → a+h ≤ q →
      0 < r → 1 ≤ R → ∀ (hσ : 0 < σ) (hs : σ ≤ h/12), σ ≤ 1 →
      Nonempty (Family S (Window.shrinking a hσ hs) G k
        (Real.sqrt r * (L * R^l * σ⁻¹^j)) (r*σ)) :=
  S.step_synthesis (S.symbols k) N p q

end NavierStokes.BoundaryDirection.Patch
