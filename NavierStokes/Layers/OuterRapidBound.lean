module

public import NavierStokes.Layers.OuterAssemble
public import NavierStokes.Remainder.LayerNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform source, speed, strain and gradient bounds for the composite field -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {Q : Set (Point d)} {x y : D.VGraph} {δ s : ℝ} {Y : Family d}
   (H : OuterResponse D Q ε x y Y) (L : LayerResponse D ε κ Y)

open Remainder Pressure

namespace OuterResponse

theorem source_budget [NeZero d] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ {R : SpaceTime d → Point d} (hR : Continuous R),
      (∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
        D.pointNS (Y δ + L.L δ) (H.p δ + L.P δ) t z = H.F δ (t,z) + R (t,z)) →
      ∀ t ∈ Icc 0 ε, δ * ‖bodySlice D hR t‖ ≤ M ∧
        lpNorm (fun z => D.wallDist z • R (t,z)) 2 D.bulk ≤ M * δ := by
  obtain ⟨A,hA,ha⟩ := H.residual_estimate L
  obtain ⟨C,hC,h⟩ := D.layer_norms L.positive
  have hL := L.nonneg
  refine ⟨C*(A+L.C),by positivity,?_⟩
  intro δ hδ hδ' R hR he t ht
  have hu : Continuous (fun z => R (t,z)) := hR.comp (continuous_const.prodMk continuous_id)
  obtain ⟨h₁,h₂⟩ := h hδ (mul_nonneg hδ.le hA) hL hu (ha δ hδ hδ' R he t ht)
  have hs : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ'
  constructor
  · refine (mul_le_of_le_one_left (norm_nonneg _) hδ').trans ?_
    rw [bodySlice,Lp.norm_toLp]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_left hA hδ') (mul_le_of_le_one_right hL hs)) hC.le)
  · refine h₂.trans ?_
    rw [mul_assoc C,add_mul,mul_comm A δ]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_right (mul_nonneg hL hδ.le) hs)) hC.le

theorem base_budget :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
      ‖H.U t z‖ ≤ M ∧ D.wallDist z * ‖fderiv ℝ (H.U t) z‖ ≤ M := by
  have hu : OuterBounds D ε (fun _ => H.U) := OuterBounds.const H.base
  obtain ⟨A,hA,ha⟩ := hu.value
  obtain ⟨B,hB,hb⟩ := hu.grad
  obtain ⟨C,hc⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  refine ⟨A+|C| *B,by positivity,fun t ht z hz => ⟨?_,?_⟩⟩
  · exact (ha 1 zero_lt_one le_rfl t ht z hz).trans (le_add_of_nonneg_right (by positivity))
  · have hw := (le_abs_self _).trans ((hc z (subset_closure hz)).trans (le_abs_self _))
    exact (mul_le_mul hw (hb 1 zero_lt_one le_rfl t ht z hz) (norm_nonneg _) (abs_nonneg _)).trans
      (le_add_of_nonneg_left hA)

include H in
theorem velocity_budget [NeZero d] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
      δ * ‖(Y δ + L.L δ) t z‖ ≤ M ∧
      δ * D.wallDist z * ‖fderiv ℝ ((Y δ + L.L δ) t) z‖ ≤ M := by
  obtain ⟨A,hA,ha⟩ := H.lead.value
  obtain ⟨B,hB,hb⟩ := H.reg.value
  obtain ⟨C,hC,hc⟩ := H.lead.grad
  obtain ⟨E,hE,hd⟩ := H.reg.grad
  obtain ⟨W,hw⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  have hl := L.nonneg
  refine ⟨A+B+L.C+|W| *(C+E),by positivity,fun δ hδ hδ' t ht z hz => ?_⟩
  have hw' : D.wallDist z ≤ |W| := (le_abs_self _).trans ((hw z (subset_closure hz)).trans (le_abs_self _))
  have hr := (wallDist_pos hz).le
  have hl' := (L.size δ hδ hδ' t ht z hz).1
  have h₁ := ha δ hδ hδ' t ht z hz
  have h₂ := hb δ hδ hδ' t ht z hz
  have h₃ := hc δ hδ hδ' t ht z hz
  have h₄ := hd δ hδ hδ' t ht z hz
  have hvel : δ * ‖Y δ t z‖ ≤ A+B := by
    rw [H.split,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ.le).trans ?_
    rw [mul_add,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),← mul_assoc,
      mul_inv_cancel₀ hδ.ne',one_mul]
    exact add_le_add h₁ ((mul_le_of_le_one_left (norm_nonneg _) hδ').trans h₂)
  have hgrad : δ * ‖fderiv ℝ (Y δ t) z‖ ≤ C+E := by
    have hA := (flow_slice (H.lead.smooth δ) t).differentiable (by simp) z
    have hB := (flow_slice (H.reg.smooth δ) t).differentiable (by simp) z
    rw [H.split,Pi.add_apply,Pi.smul_apply,fderiv_add (hA.const_smul δ⁻¹) hB,
      fderiv_const_smul hA]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ.le).trans ?_
    rw [mul_add,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),← mul_assoc,
      mul_inv_cancel₀ hδ.ne',one_mul]
    exact add_le_add h₃ ((mul_le_of_le_one_left (norm_nonneg _) hδ').trans h₄)
  constructor
  · rw [Pi.add_apply,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ.le).trans ?_
    rw [mul_add]
    exact (add_le_add hvel ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hr (norm_nonneg _))) hδ.le).trans hl')).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [Pi.add_apply,fderiv_add ((flow_slice (H.sol.1 δ) t).differentiable (by simp) z)
      ((flow_slice (L.layer δ hδ hδ') t).differentiable (by simp) z)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hδ.le hr)).trans ?_
    rw [mul_add,mul_right_comm δ (D.wallDist z),mul_comm (δ * _),mul_assoc δ]
    have hy := mul_le_mul hw' hgrad (mul_nonneg hδ.le (norm_nonneg _)) (abs_nonneg _)
    have hk := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (norm_nonneg (L.L δ t z))) hδ.le).trans hl'
    linarith only [hA,hB,hy,hk]

end OuterResponse

end NavierStokes.Layers
