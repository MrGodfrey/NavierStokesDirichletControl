module

public import NavierStokes.Potential.Variational
import Mathlib.Tactic.FieldSimp

/-!
# The normalized weak Neumann solver

The sign convention is Δu = f − mean(f). The variational identity
holds against every H¹ test function, including constants.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {d : ℕ} (D : Domain d)

def centered : D.Bulk ℝ →L[ℝ] D.Bulk ℝ :=
  ContinuousLinearMap.id ℝ _ -
    ((volume.real D.carrier)⁻¹ • D.scalarMass).smulRight D.scalarOne

theorem centered_apply (f : D.Bulk ℝ) :
    D.centered f = f - (D.scalarMass f / volume.real D.carrier) • D.scalarOne := by
  rw [div_eq_inv_mul]
  rfl

theorem centered_ae (f : D.Bulk ℝ) :
    ⇑(D.centered f) =ᵐ[D.bulk] fun x => f x - (∫ y, f y ∂D.bulk) / volume.real D.carrier := by
  rw [centered_apply,scalarMass_eq]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Lp.coeFn_smul ((∫ y, f y ∂D.bulk) / volume.real D.carrier) D.scalarOne,
    D.scalarOne_ae] with x hx hy
  simp [hx,hy]

theorem centered_mass (f : D.Bulk ℝ) : D.scalarMass (D.centered f) = 0 := by
  rw [centered_apply,map_sub,map_smul,scalarMass_one,smul_eq_mul,
    div_mul_cancel₀ _ D.volume_real_pos.ne',sub_self]

theorem centered_eq {f : D.Bulk ℝ} (hm : D.scalarMass f = 0) : D.centered f = f := by
  simp [centered_apply,hm]

def neumannLoad : D.Bulk ℝ →L[ℝ] StrongDual ℝ D.ScalarH1 :=
  -((innerSL ℝ).bilinearComp D.centered D.scalarEmbed)

theorem neumannLoad_apply (f : D.Bulk ℝ) (v : D.ScalarH1) :
    D.neumannLoad f v = -⟪D.centered f,v.val.fst⟫ := rfl

theorem neumannLoad_one (f : D.Bulk ℝ) : D.neumannLoad f D.constantJet = 0 := by
  rw [neumannLoad_apply,real_inner_comm]
  exact neg_eq_zero.mpr (D.centered_mass f)

variable [NeZero d]

def neumann : D.Bulk ℝ →L[ℝ] D.ScalarH1 := D.solveLoad ∘L D.neumannLoad

theorem neumann_mass (f : D.Bulk ℝ) : D.scalarMass (D.neumann f).val.fst = 0 :=
  D.solveLoad_mass (D.neumannLoad_one f)

theorem neumann_weak (f : D.Bulk ℝ) (v : D.ScalarH1) :
    ⟪(D.neumann f).val.snd,v.val.snd⟫ = -⟪D.centered f,v.val.fst⟫ := by
  have h : D.neumannForm (D.neumann f) v = D.neumannLoad f v :=
    D.solveLoad_eq (D.neumannLoad f) v
  rwa [neumannForm_apply,neumann_mass,zero_mul,add_zero,neumannLoad_apply] at h

theorem neumann_unique {f : D.Bulk ℝ} {u : D.ScalarH1} (hm : D.scalarMass u.val.fst = 0)
    (h : ∀ v : D.ScalarH1, ⟪u.val.snd,v.val.snd⟫ = -⟪D.centered f,v.val.fst⟫) :
    u = D.neumann f := by
  apply D.solveLoad_unique (F := D.neumannLoad f)
  intro v
  rw [neumannForm_apply,hm,zero_mul,add_zero,h,neumannLoad_apply]

theorem neumann_bound (f : D.Bulk ℝ) :
    ‖D.neumann f‖ ≤ ‖D.neumann‖ * ‖D.centered f‖ := by
  have he : D.neumann f = D.neumann (D.centered f) := by
    apply D.neumann_unique (D.neumann_mass f)
    intro v
    rw [D.centered_eq (D.centered_mass f),D.neumann_weak]
  rw [he]
  exact D.neumann.le_opNorm _

end
end NavierStokes.Domain
