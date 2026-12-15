module

public import NavierStokes.Stokes.TransportZero

/-! # Change of variables for each term of the mixed Stokes form -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.Motion

variable {d : ℕ} [NeZero d] {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P) {p : P} {A : D.Reparam} (ha : A.f = M.phi p)

theorem column_pull (ha : A.f = M.phi p) (hi : (M.chain p).IsInvertible)
    (U : D.StokesX) (i : Fin d) :
    M.column i p (pullPair ha U) = D.diagonal A.pull (D.scalarColumn i U.1.val.snd) := by
  change M.gradient p (D.componentH1 i (pullDirichlet ha U.1)) = _
  rw [pullDirichlet_component,M.gradient_pull ha hi]
  rfl

theorem velocityForm_pull (ha : A.f = M.phi p) (hj : ∀ x, 0 < M.J p x)
    (hi : (M.chain p).IsInvertible) (U Z : D.StokesX) (i : Fin d) :
    M.velocityForm i p (pullPair ha U) (pullPair ha Z) =
      ⟪D.scalarColumn i U.1.val.snd,D.scalarColumn i Z.1.val.snd⟫ := by
  rw [M.velocityForm_apply,M.column_pull ha hi,M.column_pull ha hi,
    PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [diagonal_apply]
  exact (inner_change A ha hj _ _).symm

theorem divForm_pull (ha : A.f = M.phi p) (hi : (M.chain p).IsInvertible) (U : D.StokesX) :
    M.divForm p (pullPair ha U) = A.pull (D.traceDerivs U.1.val.snd) := by
  simp only [M.divForm_apply,M.column_pull ha hi,D.traceDerivs_eq_sum,map_sum,D.diagonal_apply]

omit [NeZero d] in
theorem massForm_pull (ha : A.f = M.phi p) (hj : ∀ x, 0 < M.J p x) (U : D.StokesX) :
    M.massForm p (pullPair ha U) = D.scalarMass U.2 := by
  change D.scalarMass (M.weight p (A.pull U.2)) = _
  rw [scalarMass_eq,scalarMass_eq,integral_change A ha hj (⇑U.2)]
  apply integral_congr_ae
  filter_upwards [D.mulFamily_ae M.smooth_J p (A.pull U.2),A.pull_ae U.2] with x hx hy
  rw [weight,hx,hy]
  rfl

theorem saddleForm_pull (ha : A.f = M.phi p) (hj : ∀ x, 0 < M.J p x)
    (hi : (M.chain p).IsInvertible) (U Z : D.StokesX) :
    M.saddleForm p (pullPair ha U) (pullPair ha Z) = D.saddle U Z := by
  simp only [M.saddleForm_apply,M.velocityForm_pull ha hj hi,M.divForm_pull ha hi,
    M.massForm_pull ha hj,D.saddle_apply,D.derivs_inner_columns]
  rw [show (pullPair ha U).2 = A.pull U.2 from rfl,show (pullPair ha Z).2 = A.pull Z.2 from rfl,
    ← inner_change A ha hj,← inner_change A ha hj]

end NavierStokes.Domain.Motion
