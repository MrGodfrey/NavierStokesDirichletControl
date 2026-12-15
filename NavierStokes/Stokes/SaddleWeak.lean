module

public import NavierStokes.Stokes.PressureRiesz
public import NavierStokes.Energy.PhysicalStage

/-! # The Stokes weak problem with a prescribed mean-zero divergence -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def h10Gradient : D.H10Graph →L[ℝ] D.Derivs (Point d) :=
  WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d)) ∘L D.H10Graph.subtypeL

def h10Stiffness : D.H10Graph →L[ℝ] StrongDual ℝ D.H10Graph :=
  (innerSL ℝ).bilinearComp D.h10Gradient D.h10Gradient

theorem h10Stiffness_apply (u v : D.H10Graph) :
    D.h10Stiffness u v = ⟪u.val.snd,v.val.snd⟫ := rfl

def vStiffness : D.VGraph →L[ℝ] D.VDual :=
  D.h10Stiffness.bilinearComp D.vToDirichlet D.vToDirichlet

theorem vStiffness_apply (u v : D.VGraph) :
    D.vStiffness u v = ⟪u.val.snd,v.val.snd⟫ := rfl

variable [NeZero d]

theorem vStiffness_coercive : IsCoercive D.vStiffness := by
  refine ⟨D.graphFactor⁻¹,inv_pos.mpr D.graphFactor_pos,fun v => ?_⟩
  rw [mul_assoc,← sq,D.vStiffness_apply,real_inner_self_eq_norm_sq,
    inv_mul_le_iff₀ D.graphFactor_pos]
  exact D.VGraph_coercive v

theorem solve_coercive {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {A : X →L[ℝ] StrongDual ℝ X} (h : IsCoercive A) (F : StrongDual ℝ X) :
    ∃ v, ∀ z, A v z = F z := by
  let e := h.continuousLinearEquivOfBilin.trans (toDual ℝ X).toContinuousLinearEquiv
  refine ⟨e.symm F,fun z => ?_⟩
  have he : e (e.symm F) z = A (e.symm F) z :=
    h.continuousLinearEquivOfBilin_apply _ _
  rw [← he, e.apply_symm_apply]

theorem solve_prescribed_divergence (F : StrongDual ℝ D.H10Graph) (g : D.MeanZero) :
    ∃ (u : D.H10Graph) (p : D.MeanZero), D.divergence u = g ∧
      ∀ z : D.H10Graph, ⟪u.val.snd,z.val.snd⟫ - ⟪p.val,D.traceDerivs z.val.snd⟫ = F z := by
  let w := D.divLift g
  let B := (F - D.h10Stiffness w) ∘L D.vToDirichlet
  obtain ⟨v,hv⟩ := @solve_coercive D.VGraph _
    (@Submodule.innerProductSpace ℝ (D.Jet (Point d)) _ _ _ D.VGraph) _ D.vStiffness
    D.vStiffness_coercive B
  let u := w + D.vToDirichlet v
  have hd : D.divergence u = g := by
    have hv : D.divergence (D.vToDirichlet v) = 0 :=
      (D.divergence_eq_zero_iff _).mpr v.property
    rw [show u = w + D.vToDirichlet v from rfl,map_add,hv,add_zero]
    exact D.divergence_divLift g
  let R := D.h10Stiffness u - F
  have hR (z : D.VGraph) : R (D.vToDirichlet z) = 0 := by
    have he := hv z
    change D.h10Stiffness (D.vToDirichlet v) (D.vToDirichlet z) =
      F (D.vToDirichlet z) - D.h10Stiffness w (D.vToDirichlet z) at he
    change D.h10Stiffness (w + D.vToDirichlet v) (D.vToDirichlet z) - F (D.vToDirichlet z) = 0
    rw [map_add,add_apply,he,add_comm,sub_add_cancel,sub_self]
  refine ⟨u,D.recoverPressure R,hd,fun z => ?_⟩
  have he := D.recoverPressure_spec R hR z
  change ⟪u.val.snd,z.val.snd⟫ - F z = ⟪(D.recoverPressure R).val,D.traceDerivs z.val.snd⟫ at he
  rw [← he,sub_sub_cancel]

end NavierStokes.Domain
