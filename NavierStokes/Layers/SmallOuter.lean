module

public import NavierStokes.Layers.SmallRepair
import Mathlib.Tactic.Linarith

/-! # Small harmonic outer corrections and finite superposition -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {a b : ℝ} {L K : Family d}

theorem flow_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → Point d → E} (hA : ContDiff ℝ ∞ A.uncurry) (t : ℝ) : ContDiff ℝ ∞ (A t) :=
  hA.comp ((contDiff_const (c := t)).prodMk contDiff_id)

structure Outer (D : Domain d) (I : Set ℝ) (L : Family d) : Prop where
  data : ∀ δ, ∃ H : Potential D I, H.R = L δ
  small : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ I, ∀ x ∈ D.carrier,
    ‖L δ t x‖ + ‖fderiv ℝ (L δ t) x‖ ≤ C * δ

namespace Outer

theorem zero : Outer D I 0 := by
  refine ⟨fun δ => ⟨⟨0,0,contDiff_const,contDiff_const,?_,?_⟩,rfl⟩,0,le_rfl,by simp⟩
  · intro t _ x _
    simp [gradient]
  · intro t _ x _
    simp [Piola.div]

theorem add (h : Outer D I L) (k : Outer D I K) : Outer D I (L+K) := by
  constructor
  · intro δ
    obtain ⟨H,he⟩ := h.data δ
    obtain ⟨J,hj⟩ := k.data δ
    refine ⟨⟨H.R + J.R,H.P + J.P,H.field.add J.field,H.pressure.add J.pressure,?_,?_⟩,
      congrArg₂ (· + ·) he hj⟩
    · intro t ht x hx
      rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,← H.grad t ht hx,← J.grad t ht hx]
      rw [gradient,fderiv_add ((flow_slice H.pressure t).differentiable (by simp) _)
        ((flow_slice J.pressure t).differentiable (by simp) _),map_add]
      rfl
    · intro t ht x hx
      rw [Pi.add_apply,Piola.div,fderiv_add ((flow_slice H.field t).differentiable (by simp) _)
        ((flow_slice J.field t).differentiable (by simp) _),map_add,← Piola.div,← Piola.div,
        H.sol t ht x hx,J.sol t ht x hx,add_zero]
  · obtain ⟨C,hC,hc⟩ := h.small
    obtain ⟨B,hB,hb⟩ := k.small
    refine ⟨C+B,add_nonneg hC hB,fun δ hδ h1 t ht x hx => ?_⟩
    obtain ⟨H,he⟩ := h.data δ
    obtain ⟨J,hj⟩ := k.data δ
    have hl : ContDiff ℝ ∞ (L δ t) := he ▸ flow_slice H.field t
    have hk : ContDiff ℝ ∞ (K δ t) := hj ▸ flow_slice J.field t
    simp only [Pi.add_apply,fderiv_add (hl.differentiable (by simp) x)
      (hk.differentiable (by simp) x),add_mul]
    apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    linarith [hc δ hδ h1 t ht x hx,hb δ hδ h1 t ht x hx]

theorem sum {ι : Type} [Fintype ι] {F : ι → Family d} (h : ∀ j, Outer D I (F j)) :
    Outer D I (∑ j, F j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i a hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Outer

namespace Potential

variable (H : Potential D I)

def oscillate (m : ℝ → ℝ) (g : Osc) (δ t : ℝ) :=
  (δ * m δ * g (t/δ^2)) • H.R t

theorem oscillate_outer (hi : IsCompact I) {g : Osc} (hg : Trig g)
    {m : ℝ → ℝ} (hm : ∀ δ, 0 < δ → δ ≤ 1 → ‖m δ‖ ≤ 1) :
    Outer D I (H.oscillate m g) := by
  constructor
  · intro δ
    let w := fun t => δ * m δ * g (t/δ^2)
    have hs : ContDiff ℝ ∞ (fun p : ℝ × Point d => w p.1) :=
      contDiff_const.mul (hg.smooth.comp (contDiff_fst.div_const _))
    refine ⟨⟨H.oscillate m g δ,fun t => w t • H.P t,hs.smul H.field,
      hs.smul H.pressure,?_,?_⟩,rfl⟩
    · intro t ht x hx
      change gradient (w t • H.P t) x = w t • H.R t x
      rw [← H.grad t ht hx,gradient,fderiv_const_smul
        ((flow_slice H.pressure t).differentiable (by simp) x),map_smul]
      rfl
    · intro t ht x hx
      rw [oscillate,Piola.div,fderiv_const_smul ((flow_slice H.field t).differentiable (by simp) _),
        map_smul,← Piola.div,H.sol t ht x hx,smul_zero]
  · obtain ⟨C,hC⟩ := (hi.prod D.compact_closure).exists_bound_of_continuousOn
      (H.field.continuous.norm.add (spatial_smooth H.field).continuous.norm).continuousOn
    obtain ⟨M,hM,hg'⟩ := hg.bounded
    refine ⟨M * max 0 C,mul_nonneg hM (le_max_left ..),fun δ hδ h1 t ht x hx => ?_⟩
    have hh : ‖H.R t x‖ + ‖fderiv ℝ (H.R t) x‖ ≤ max 0 C := by
      have h := hC (t,x) ⟨ht,subset_closure hx⟩
      simp only [Pi.add_apply,Function.uncurry_apply_pair,Real.norm_of_nonneg
        (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
      exact h.trans (le_max_right _ _)
    rw [oscillate,Pi.smul_apply,norm_smul,
      fderiv_const_smul ((flow_slice H.field t).differentiable (by simp) _),
      norm_smul,← mul_add,norm_mul,norm_mul,Real.norm_of_nonneg hδ.le,mul_comm _ δ,← mul_assoc δ]
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right hδ.le (hm _ hδ h1))
      (hg' _) (norm_nonneg _) hδ.le) hh (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hδ.le hM)

end Potential
end NavierStokes.Domain.TubeWidth
