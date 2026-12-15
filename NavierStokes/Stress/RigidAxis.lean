module

public import NavierStokes.Stress.RigidSelection
import Mathlib.Tactic.FinCases

/-!
# Tangent rigid motions and their normalized generator

The angular rate is injective on the tangent subspace. When this
subspace is nontrivial its unique rate-one element determines a
vertical axis and generates every tangent horizontal rigid motion.
-/

@[expose] public section

namespace NavierStokes.Stress.External.Rigid

noncomputable section

open Set
open scoped RealInnerProductSpace

variable (D : Domain 3)

theorem field_add (p q x : Point 3) : field (p+q) x = field p x + field q x := by
  change base (p+q) + (p+q) 2 • turn x =
    base p + p 2 • turn x + (base q + q 2 • turn x)
  simp only [base, PiLp.add_apply, add_smul]
  abel

theorem field_smul (r : ℝ) (p x : Point 3) : field (r • p) x = r • field p x := by
  change base (r • p) + (r • p) 2 • turn x = r • (base p + p 2 • turn x)
  simp only [base, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add]

def tangent : Submodule ℝ (Point 3) where
  carrier := tangentMotions D field
  zero_mem' := by
    intro y
    change ⟪D.normal y.val, field 0 y.val⟫ = 0
    simp [field_apply]
  add_mem' := by
    intro p q hp hq y
    change ⟪D.normal y.val, field (p+q) y.val⟫ = 0
    rw [field_add, inner_add_right]
    exact (congrArg₂ (· + ·) (hp y) (hq y)).trans (zero_add _)
  smul_mem' := by
    intro r p hp y
    change ⟪D.normal y.val, field (r • p) y.val⟫ = 0
    rw [field_smul, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (hp y)

def rate : tangent D →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj 2).toLinearMap.comp (tangent D).subtype

theorem rate_injective : Function.Injective (rate D) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  change p.val 2 = 0 at hp
  have h := translation_zero (D := D) (base p.val) (by
    intro x hx
    have h' : ⟪D.normal x, base p.val + p.val 2 • turn x⟫ = 0 := p.property ⟨x,hx⟩
    rw [hp,zero_smul,add_zero] at h'
    exact h'.le)
  have h0 := congrArg (fun y : Point 3 => y 0) h
  have h1 := congrArg (fun y : Point 3 => y 1) h
  simp [base,axis,EuclideanSpace.single] at h0 h1
  apply Subtype.ext
  change p.val = 0
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [h0,h1,hp]

theorem tangent_dim : Module.finrank ℝ (tangent D) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (rate_injective D)

theorem generator (hn : tangent D ≠ ⊥) :
    ∃! p : tangent D, rate D p = 1 ∧ ∀ q : tangent D, q = rate D q • p := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let q : tangent D := ⟨x,hx⟩
  have hq : rate D q ≠ 0 := by
    intro h
    have hz := rate_injective D (h.trans (map_zero _).symm)
    exact hne (congrArg Subtype.val hz)
  let p := (rate D q)⁻¹ • q
  have hp : rate D p = 1 := by unfold p; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hq]
  refine ⟨p, ⟨hp, fun r => rate_injective D ?_⟩, fun r hr => rate_injective D (hr.1.trans hp.symm)⟩
  rw [map_smul, hp, smul_eq_mul, mul_one]

theorem axis_zeros (p x : Point 3) (hp : p 2 = 1) :
    field p x = 0 ↔ x 0 = -p 1 ∧ x 1 = p 0 := by
  rw [field_apply, hp, one_mul, one_mul]
  constructor
  · intro he
    have h0 := congrArg (fun y : Point 3 => y 0) he
    have h1 := congrArg (fun y : Point 3 => y 1) he
    simp [axis,EuclideanSpace.single] at h0 h1
    exact ⟨eq_neg_of_add_eq_zero_right h1, (sub_eq_zero.mp h0).symm⟩
  · rintro ⟨hx,hy⟩
    simp [hx,hy]

end
end NavierStokes.Stress.External.Rigid
