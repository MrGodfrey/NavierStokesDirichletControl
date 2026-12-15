module

public import NavierStokes.Remainder.Fast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symmetrizing a real operator preserves its diagonal quadratic form -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


open ContinuousLinearMap

def transposeL : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) where
  toFun := adjoint
  map_add' := map_add adjoint
  map_smul' c T := by simp
  cont := adjoint.continuous

def selfPart : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ _ + transposeL)

theorem selfPart_eq (T : H →L[ℝ] H) : selfPart T = (1/2:ℝ) • (T + adjoint T) := rfl

theorem selfPart_norm (T : H →L[ℝ] H) : ‖selfPart T‖ ≤ ‖T‖ := by
  rw [selfPart_eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h := norm_add_le T (adjoint T)
  rw [adjoint.norm_map] at h
  linarith only [h]

theorem selfPart_symmetric (T : H →L[ℝ] H) : (selfPart T).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪selfPart T x,y⟫ = ⟪x,selfPart T y⟫
  simp only [selfPart_eq,smul_apply,add_apply,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,adjoint_inner_left,adjoint_inner_right]
  ring

theorem selfPart_work (T : H →L[ℝ] H) (x : H) : ⟪selfPart T x,x⟫ = ⟪T x,x⟫ := by
  rw [selfPart_eq,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    adjoint_inner_left,real_inner_comm x (T x)]
  ring

end NavierStokes.Remainder
