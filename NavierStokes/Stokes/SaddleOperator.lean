module

public import NavierStokes.Stokes.SaddleData

/-! # Isomorphism theorem for the Dirichlet Stokes operator with a mean penalty -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem h10Gradient_injective (u : D.H10Graph) (hu : u.val.snd = 0) : u = 0 := by
  have hb := D.poincare_closure (z := u.val) u.property
  rw [hu,norm_zero,mul_zero,norm_le_zero_iff] at hb
  apply Subtype.ext
  exact WithLp.ofLp_injective 2 (Prod.ext hb hu)

omit [NeZero d] in
theorem saddle_energy (U : D.StokesX) :
    D.saddle U U = ‖U.1.val.snd‖ ^ 2 + D.scalarMass U.2 ^ 2 := by
  rw [D.saddle_apply,real_inner_comm (D.traceDerivs U.1.val.snd),sub_add_cancel,
    real_inner_self_eq_norm_sq,sq (D.scalarMass _)]

theorem saddle_zero (U : D.StokesX) (h : D.saddle U = 0) : U = 0 := by
  have he := D.saddle_energy U
  rw [h] at he
  have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he.symm
  have hu : U.1 = 0 := D.h10Gradient_injective _ (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.1))
  have hm : D.scalarMass U.2 = 0 := sq_eq_zero_iff.mp hz.2
  let p : D.MeanZero := ⟨U.2,hm⟩
  let z := D.divLift p
  have hd : D.traceDerivs z.val.snd = U.2 := congrArg Subtype.val (D.divergence_divLift p)
  have hv := D.saddle_apply U (z,0)
  rw [h,hu,hm] at hv
  change (0 : ℝ) = ⟪(0 : D.Derivs (Point d)),z.val.snd⟫ - ⟪U.2,D.traceDerivs z.val.snd⟫ +
    ⟪_,(0 : D.Bulk ℝ)⟫ + 0 * _ at hv
  rw [hd,inner_zero_left,inner_zero_right,zero_mul,add_zero,add_zero,zero_sub,
    eq_comm,neg_eq_zero,inner_self_eq_zero] at hv
  exact Prod.ext hu hv

def saddleEquiv : D.StokesX ≃L[ℝ] D.StokesDual :=
  ContinuousLinearEquiv.ofBijective (E := D.StokesX) (F := D.StokesDual)
    (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) D.saddle (LinearMap.ker_eq_bot'.mpr D.saddle_zero)
    (LinearMap.range_eq_top.mpr D.saddle_surjective)

theorem saddle_invertible : D.saddle.IsInvertible := ⟨D.saddleEquiv,rfl⟩

def saddleSolve : D.StokesDual →L[ℝ] D.StokesX := D.saddleEquiv.symm.toContinuousLinearMap

@[simp] theorem saddle_solve (F : D.StokesDual) : D.saddle (D.saddleSolve F) = F :=
  D.saddleEquiv.apply_symm_apply F

@[simp] theorem solve_saddle (U : D.StokesX) : D.saddleSolve (D.saddle U) = U :=
  D.saddleEquiv.symm_apply_apply U

end NavierStokes.Domain
