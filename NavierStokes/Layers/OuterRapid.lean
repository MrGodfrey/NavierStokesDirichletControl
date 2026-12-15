module

public import NavierStokes.Layers.OuterRapidBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passage from the layer estimates to the physical rapid-family criterion -/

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

theorem strain_budget :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
      ‖H.P δ t z‖ ≤ M ∧ ‖fderiv ℝ (H.A δ t) z‖ ≤ M ∧
      ‖deriv (fun u => H.P δ u z) t - (δ^2)⁻¹ • fderiv ℝ (H.A δ t) z‖ ≤ M ∧
      D.wallDist z^2 *
        ‖fderiv ℝ ((Y δ + L.L δ) t) z - δ⁻¹ • fderiv ℝ (H.A δ t) z‖ ≤
          M * D.wallDist z^2 + (24*κ + L.C*δ) := by
  obtain ⟨A,hA,ha⟩ := H.primitiveBound
  obtain ⟨B,hB,hb⟩ := H.lead.grad
  obtain ⟨C,hC,hc⟩ := H.rateBound
  obtain ⟨E,hE,he⟩ := H.reg.grad
  let M := A+B+C+E
  have hm : E ≤ M := by unfold M; linarith
  refine ⟨M,hE.trans hm,fun δ hδ hδ' t ht z hz => ⟨?_,?_,?_,?_⟩⟩
  · exact (ha δ hδ hδ' t ht z hz).trans (by unfold M; linarith)
  · exact (hb δ hδ hδ' t ht z hz).trans (by unfold M; linarith)
  · exact (hc δ hδ hδ' t ht z hz).trans (by unfold M; linarith)
  · have h₁ := (flow_slice (H.lead.smooth δ) t).differentiable (by simp) z
    have h₂ := (flow_slice (H.reg.smooth δ) t).differentiable (by simp) z
    have h₃ := (flow_slice (L.layer δ hδ hδ') t).differentiable (by simp) z
    rw [Pi.add_apply,fderiv_add ((flow_slice (H.sol.1 δ) t).differentiable (by simp) z) h₃,
      H.split,Pi.add_apply,Pi.smul_apply,fderiv_add (h₁.const_smul δ⁻¹) h₂,
      fderiv_const_smul h₁,add_assoc,add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add,mul_comm M]
    exact add_le_add (mul_le_mul_of_nonneg_left ((he δ hδ hδ' t ht z hz).trans hm)
      (sq_nonneg _)) (L.size δ hδ hδ' t ht z hz).2

include H L in
theorem rapid_family [NeZero d] {K : ℝ} (hκ : 24 * κ < K) :
    ∃ s ∈ Ico 0 ε, ∃ M : ℝ, 0 ≤ M ∧ D.RapidFamily Q ε s M K x y := by
  obtain ⟨s,hs,htail⟩ := H.common_tail L
  obtain ⟨A,hA,ha⟩ := H.source_budget L
  obtain ⟨B,hB,hb⟩ := H.base_budget
  obtain ⟨C,hC,hc⟩ := H.velocity_budget L
  obtain ⟨E,hE,he⟩ := H.strain_budget L
  let M := A+B+C+E
  have hAM : A ≤ M := by unfold M; linarith
  have hBM : B ≤ M := by unfold M; linarith
  have hCM : C ≤ M := by unfold M; linarith
  have hEM : E ≤ M := by unfold M; linarith
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), 24*κ + L.C*δ < K := by
    have h : Continuous (fun δ : ℝ => 24*κ + L.C*δ) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact ((h.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show 24*κ + L.C*0 < K by simpa using hκ))).filter_mono nhdsWithin_le_nhds
  refine ⟨s,hs,M,hA.trans hAM,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one),hsmall] with δ hδ hδ' hsmall'
  have h₀ : 0 < δ := hδ
  have h₁ : δ ≤ 1 := le_of_lt hδ'
  obtain ⟨R,hR,hEq⟩ := H.residual_exists L h₀ h₁
  obtain ⟨hY,hp,hdiv,hwall⟩ := H.with_layer L h₀ h₁
  obtain ⟨hx,hy,ht⟩ := htail δ h₀ h₁
  refine ⟨Y δ + L.L δ,H.p δ + L.P δ,H.F δ,R,H.smooth δ,H.compact δ,H.support δ,hR,hY,
    fun t _ => flow_slice hp t,hdiv,hwall,hEq,?_,?_,hx,hy⟩
  · have hsrc := ha δ h₀ h₁ hR hEq
    have hvel := hc δ h₀ h₁
    have hosc := he δ h₀ h₁
    refine ⟨fun t ht z hz => (hvel t (Ioo_subset_Icc_self ht) z hz).1.trans hCM,
      fun t ht z hz => (hvel t (Ioo_subset_Icc_self ht) z hz).2.trans hCM,
      fun t ht => (hsrc t (Ioo_subset_Icc_self ht)).1.trans hAM,
      fun t ht => (hsrc t (Ioo_subset_Icc_self ht)).2.trans (mul_le_mul_of_nonneg_right hAM h₀.le),
      H.P δ,H.primitive δ,fun t ht z hz => (hosc t ht z hz).1.trans hEM,fun t ht => ?_⟩
    refine ⟨fderiv ℝ (H.A δ t),(flow_slice (H.lead.smooth δ) t).continuous_fderiv (by simp),
      fun z hz => ?_⟩
    obtain ⟨_,h₁',h₂',h₃'⟩ := hosc t (Ioo_subset_Icc_self ht) z hz
    exact ⟨h₁'.trans hEM,h₂'.trans hEM,
      h₃'.trans (add_le_add (mul_le_mul_of_nonneg_right hEM (sq_nonneg _)) hsmall'.le)⟩
  · intro t hu z hz
    obtain ⟨h₁',h₂',h₃'⟩ := ht t hu z hz
    have hi : t ∈ Icc 0 ε := ⟨hs.1.trans hu.1.le,hu.2.le⟩
    have h := hEq t hi z hz
    rw [h₃'] at h
    rw [h₁',h₂']
    exact ⟨(add_left_cancel (h.symm.trans (add_zero _).symm)),
      (hb t hi z hz).1.trans hBM,(hb t hi z hz).2.trans hBM⟩

end OuterResponse

end NavierStokes.Layers
