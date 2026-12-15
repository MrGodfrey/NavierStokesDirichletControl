module

public import NavierStokes.Three.WallPoint
public import NavierStokes.Layers.ComplexBasis
import Mathlib.Tactic.Ring

/-! # Real linear combinations of the complex wall responses -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {I : Set ℝ} {k : ℕ} {B C κ δ : ℝ}

namespace LayerSize

open Layers

theorem response [Fintype ι] [Fintype J] {a b t : ℝ}
    {n : ι → ℕ} {u : ι → ℂ} {A : ι → ℝ → Point 3 → Point 3}
    {c : FourierSum 3 J}
    (R : ComplexResponse T a b n u A c δ C κ) (ht : t ∈ Icc a b) (hδ : 0 ≤ δ) :
    LayerSize T κ δ C (R.L t) := by
  refine ⟨R.off t,fun x hx => ?_,R.normal t ht⟩
  exact (le_add_of_nonneg_right
    (mul_nonneg (add_nonneg Metric.infDist_nonneg hδ) (norm_nonneg _))).trans (R.size t ht x hx)

theorem weaken {u : Point 3 → Point 3} {κ' : ℝ} (hu : LayerSize T κ δ C u)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hκ : κ' ≤ κ) : LayerSize T κ' δ C u := by
  have h (x) : C * envelope D κ δ x ≤ C * envelope D κ' δ x :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hκ) Metric.infDist_nonneg) hδ)) hC
  exact ⟨hu.off,fun x hx => (hu.size x hx).trans (h x),
    fun x hx => (hu.normal x hx).trans (mul_le_mul_of_nonneg_left (h x) hδ)⟩

theorem smul {u : Point 3 → Point 3} {r : ℝ} (hu : LayerSize T κ δ C u)
    (hr : ‖r‖ ≤ B) : LayerSize T κ δ (C*B) (r • u) := by
  refine ⟨fun x hx => by rw [Pi.smul_apply,hu.off _ hx,smul_zero],?_,?_⟩
  · intro x hx
    rw [Pi.smul_apply,norm_smul]
    exact (mul_le_mul hr (hu.size x hx) (norm_nonneg _) ((norm_nonneg _).trans hr)).trans_eq
      (by ring)
  intro x hx
  rw [Pi.smul_apply,real_inner_smul_right,abs_mul]
  rw [Real.norm_eq_abs] at hr
  exact (mul_le_mul hr (hu.normal x hx) (abs_nonneg _) ((abs_nonneg _).trans hr)).trans_eq
    (by ring)

theorem sum [Fintype ι] {u : ι → Point 3 → Point 3} {c : ι → ℝ}
    (hu : ∀ i, LayerSize T κ δ (c i) (u i)) :
    LayerSize T κ δ (∑ i, c i) (fun x => ∑ i, u i x) := by
  refine ⟨fun x hx => Finset.sum_eq_zero (fun i _ => (hu i).off _ hx),?_,?_⟩
  · intro x hx
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (hu i).size x hx))
  intro x hx
  rw [inner_sum,Finset.sum_mul,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hu i).normal _ hx)

theorem combine [Fintype ι] {u : ι → Point 3 → Point 3} {c k r : ι → ℝ}
    (hu : ∀ i, LayerSize T (k i) δ (c i) (u i))
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, κ ≤ k i) (hr : ∀ i, ‖r i‖ ≤ B) :
    LayerSize T κ δ ((∑ i, c i)*B) (fun x => ∑ i, r i • u i x) := by
  rw [Finset.sum_mul]
  exact sum (fun i => ((hu i).weaken hδ (hc i) (hk i)).smul (hr i))

end LayerSize

end NavierStokes.Three
