module

public import NavierStokes.Linear.SmoothingInterior
public import NavierStokes.Observability.UniformSupport

/-! # Smooth interior controls on every short subinterval of a fixed background -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes


open Metric

theorem smooth_interior {n : ℕ} [NeZero n] {D : Domain n} {Q : Set (Point n)}
    (G : Background n) (hd : n = 2 ∨ n = 3) (hQ : D.IsInteriorControl Q) (p q : ℝ) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ Q ∧
    ∃ c C : ℝ, c ∈ Ioc 0 (1/12) ∧ 1 ≤ C ∧
      ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∀ σ : ℝ, 0 < σ → σ ≤ c*h →
      ∃ F w d, SmoothControl D G K a h x σ (Real.exp (C*(h^4)⁻¹) * ‖x‖) F w d := by
  obtain ⟨x,r,hr,hb⟩ := hQ.exists_ball
  have hs : D.IsInteriorControl (ball x r) :=
    ⟨⟨x,mem_ball_self hr⟩,isOpen_ball,ball_subset_closedBall.trans (hb.trans hQ.2.2)⟩
  have hc : closure (ball x r) ⊆ closedBall x r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  exact (Observability.Heat.uniform_support G hd hs p q).interior
    ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hc) hQ.2.1 (hc.trans hb)

end NavierStokes.Linear
