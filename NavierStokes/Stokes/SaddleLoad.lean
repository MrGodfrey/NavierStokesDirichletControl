module

public import NavierStokes.Stokes.SaddleOperator

/-! # Body loads, normalized pressure and the solenoidal Stokes solution -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def stokesLoad : D.Velocity →L[ℝ] D.StokesDual :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ D.Velocity) (D.H10Embed ∘L D.stokesVelocity)

theorem stokesLoad_apply (f : D.Velocity) (Z : D.StokesX) :
    D.stokesLoad f Z = ⟪f,Z.1.val.fst⟫ := rfl

variable [NeZero d]

def stokesSolve : D.Velocity →L[ℝ] D.StokesX := D.saddleSolve ∘L D.stokesLoad

@[simp] theorem saddle_stokesSolve (f : D.Velocity) :
    D.saddle (D.stokesSolve f) = D.stokesLoad f := D.saddle_solve _

theorem stokesSolve_weak (f : D.Velocity) (z : D.H10Graph) :
    ⟪(D.stokesSolve f).1.val.snd,z.val.snd⟫ -
      ⟪(D.stokesSolve f).2,D.traceDerivs z.val.snd⟫ = ⟪f,z.val.fst⟫ := by
  have he := D.saddle_apply (D.stokesSolve f) (z,0)
  rw [D.saddle_stokesSolve,D.stokesLoad_apply] at he
  dsimp only at he
  rwa [inner_zero_right,add_zero,map_zero,mul_zero,add_zero,eq_comm] at he

theorem stokesSolve_test (f : D.Velocity) (q : D.Bulk ℝ) :
    ⟪D.traceDerivs (D.stokesSolve f).1.val.snd,q⟫ +
      D.scalarMass (D.stokesSolve f).2 * D.scalarMass q = 0 := by
  have he := D.saddle_apply (D.stokesSolve f) (0,q)
  rw [D.saddle_stokesSolve,D.stokesLoad_apply] at he
  change ⟪f,(0 : D.Velocity)⟫ =
    ⟪_,(0 : D.Derivs (Point d))⟫ - ⟪_,D.traceDerivs 0⟫ + ⟪_,q⟫ + _ at he
  rwa [map_zero,inner_zero_right,inner_zero_right,inner_zero_right,sub_self,
    zero_add,eq_comm] at he

theorem stokesSolve_mass (f : D.Velocity) : D.scalarMass (D.stokesSolve f).2 = 0 := by
  have he := D.stokesSolve_test f D.scalarOne
  rw [real_inner_comm,show ⟪D.scalarOne,D.traceDerivs (D.stokesSolve f).1.val.snd⟫ = 0 from
    D.traceDerivs_mass _,zero_add,D.scalarMass_one] at he
  exact (mul_eq_zero.mp he).resolve_right D.volume_real_pos.ne'

theorem stokesSolve_divergence (f : D.Velocity) : D.divergence (D.stokesSolve f).1 = 0 := by
  apply Subtype.ext
  have he := D.stokesSolve_test f (D.traceDerivs (D.stokesSolve f).1.val.snd)
  rw [D.stokesSolve_mass,zero_mul,add_zero,inner_self_eq_zero] at he
  exact he

theorem stokesSolve_mem (f : D.Velocity) : (D.stokesSolve f).1.val ∈ D.VGraph :=
  (D.divergence_eq_zero_iff _).mp (D.stokesSolve_divergence f)

theorem stokesSolve_of_test (f : D.Velocity) (v : D.VGraph)
    (hv : ∀ z : D.VGraph, ⟪v.val.snd,z.val.snd⟫ = ⟪f,z.val.fst⟫) :
    (D.stokesSolve f).1 = D.vToDirichlet v := by
  let w : D.VGraph := ⟨(D.stokesSolve f).1.val,D.stokesSolve_mem f⟩
  have hw (z : D.VGraph) : ⟪w.val.snd,z.val.snd⟫ = ⟪f,z.val.fst⟫ := by
    have hz : D.divergence (D.vToDirichlet z) = 0 :=
      (D.divergence_eq_zero_iff _).mpr z.property
    have he := D.stokesSolve_weak f (D.vToDirichlet z)
    rw [← D.divergence_val,hz] at he
    change ⟪w.val.snd,z.val.snd⟫ - ⟪_,(0 : D.Bulk ℝ)⟫ = _ at he
    rw [inner_zero_right,sub_zero] at he
    exact he
  have he : (D.vToDirichlet w - D.vToDirichlet v).val.snd = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪w.val.snd-v.val.snd,(w-v).val.snd⟫ = 0
    rw [inner_sub_left,hw,hv,sub_self]
  exact sub_eq_zero.mp (D.h10Gradient_injective _ he)

end NavierStokes.Domain
