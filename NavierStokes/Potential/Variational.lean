module

public import NavierStokes.Potential.Poincare
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Positivity

/-!
# Coercive Neumann inverse on the full scalar graph

Adding the mass product fixes constants while keeping the same space for
all loads. This is convenient for differentiation under changes of variables.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} (D : Domain d)

abbrev ScalarH1 := D.gradientGraph ℝ

def constantJet : D.ScalarH1 := by
  let z : D.Jet ℝ := WithLp.toLp 2 (D.scalarOne,0)
  have h : D.Represents z (fun _ => 1) := by
    refine ⟨contDiff_const, D.scalarOne_ae, fun i => ?_⟩
    change ⇑((0 : D.Derivs ℝ) i) =ᵐ[D.bulk] _
    simp only [PiLp.zero_apply,fderiv_fun_const]
    exact Lp.coeFn_zero _ _ _
  exact ⟨z,h.hasGrad⟩

def neumannForm : D.ScalarH1 →L[ℝ] D.ScalarH1 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D.scalarDeriv D.scalarDeriv +
    (innerSL ℝ).bilinearComp (D.scalarMass ∘L D.scalarEmbed) (D.scalarMass ∘L D.scalarEmbed)

theorem neumannForm_apply (u v : D.ScalarH1) :
    D.neumannForm u v = ⟪u.val.snd,v.val.snd⟫ + D.scalarMass u.val.fst * D.scalarMass v.val.fst := by
  change ⟪u.val.snd,v.val.snd⟫ + ⟪D.scalarMass u.val.fst,D.scalarMass v.val.fst⟫ = _
  rw [Real.inner_apply,mul_comm]

theorem neumannForm_one (u : D.ScalarH1) :
    D.neumannForm u D.constantJet = D.scalarMass u.val.fst * volume.real D.carrier := by
  rw [neumannForm_apply]
  change ⟪u.val.snd,(0 : D.Derivs ℝ)⟫ + D.scalarMass u.val.fst * D.scalarMass D.scalarOne = _
  rw [inner_zero_right,zero_add,scalarMass_one]

variable [NeZero d]

theorem neumann_coercive : IsCoercive D.neumannForm := by
  obtain ⟨c,hc,h⟩ := D.scalar_poincare
  refine ⟨c^2,by positivity,fun u => ?_⟩
  rw [mul_assoc,← sq,← mul_pow,neumannForm_apply,real_inner_self_eq_norm_sq,← sq]
  apply (pow_le_pow_left₀ (by positivity) (h u) 2).trans
  change (max ‖u.val.snd‖ ‖D.scalarMass u.val.fst‖)^2 ≤ _
  rw [Real.norm_eq_abs]
  rcases le_total ‖u.val.snd‖ |D.scalarMass u.val.fst| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

def neumannEquiv : D.ScalarH1 ≃L[ℝ] StrongDual ℝ D.ScalarH1 :=
  D.neumann_coercive.continuousLinearEquivOfBilin.trans (toDual ℝ D.ScalarH1).toContinuousLinearEquiv

theorem neumannEquiv_apply (u v : D.ScalarH1) : D.neumannEquiv u v = D.neumannForm u v :=
  D.neumann_coercive.continuousLinearEquivOfBilin_apply u v

def solveLoad : StrongDual ℝ D.ScalarH1 →L[ℝ] D.ScalarH1 :=
  D.neumannEquiv.symm.toContinuousLinearMap

theorem solveLoad_eq (F : StrongDual ℝ D.ScalarH1) (v : D.ScalarH1) :
    D.neumannForm (D.solveLoad F) v = F v := by
  rw [← neumannEquiv_apply,solveLoad,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

theorem solveLoad_unique {F : StrongDual ℝ D.ScalarH1} {u : D.ScalarH1}
    (h : ∀ v, D.neumannForm u v = F v) : u = D.solveLoad F := by
  apply D.neumannEquiv.injective
  ext v
  rw [neumannEquiv_apply,neumannEquiv_apply,h,solveLoad_eq]

theorem solveLoad_mass {F : StrongDual ℝ D.ScalarH1} (h : F D.constantJet = 0) :
    D.scalarMass (D.solveLoad F).val.fst = 0 := by
  have he := D.solveLoad_eq F D.constantJet
  rw [neumannForm_one,h] at he
  exact (mul_eq_zero.mp he).resolve_right D.volume_real_pos.ne'

end
end NavierStokes.Domain
