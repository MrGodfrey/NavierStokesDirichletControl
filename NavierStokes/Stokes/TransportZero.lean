module

public import NavierStokes.Stokes.TransportForm

/-! # Invertibility of the transported problem near the identity -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.Motion

set_option synthInstance.maxHeartbeats 85000

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P)

theorem column_zero (i : Fin d) (U : D.StokesX) :
    M.column i 0 U = D.scalarColumn i U.1.val.snd := by
  rw [column,gradient,M.chain_zero,ContinuousLinearMap.inverse_id]
  rfl

theorem velocityForm_zero (i : Fin d) (U Z : D.StokesX) :
    M.velocityForm i 0 U Z =
      ⟪D.scalarColumn i U.1.val.snd,D.scalarColumn i Z.1.val.snd⟫ := by
  rw [M.velocityForm_apply,M.column_zero,M.column_zero,M.weight_zero,D.diagonal_identity]
  rfl

theorem divForm_zero (U : D.StokesX) : M.divForm 0 U = D.traceDerivs U.1.val.snd := by
  simp only [M.divForm_apply,M.column_zero,D.traceDerivs_eq_sum]

theorem massForm_zero (U : D.StokesX) : M.massForm 0 U = D.scalarMass U.2 := by
  rw [massForm,M.weight_zero]
  rfl

theorem saddleForm_zero : M.saddleForm 0 = D.saddle := by
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro Z
  simp only [M.saddleForm_apply,M.velocityForm_zero,M.weight_zero,
    ContinuousLinearMap.id_apply,M.divForm_zero,M.massForm_zero,D.saddle_apply,
    D.derivs_inner_columns]

variable [NeZero d]

theorem saddleForm_invertible : (M.saddleForm 0).IsInvertible := by
  rw [M.saddleForm_zero]
  exact D.saddle_invertible

theorem eventually_saddle : ∀ᶠ p in 𝓝 (0 : P), (M.saddleForm p).IsInvertible :=
  M.saddleForm_smooth.continuousAt.eventually M.saddleForm_invertible.eventually_nhds

set_option maxHeartbeats 700000 in
theorem inverse_saddle_smooth : ContDiffAt ℝ ∞ (fun p => (M.saddleForm p).inverse) 0 :=
  M.saddleForm_invertible.contDiffAt_map_inverse.comp 0 M.saddleForm_smooth

end NavierStokes.Domain.Motion
