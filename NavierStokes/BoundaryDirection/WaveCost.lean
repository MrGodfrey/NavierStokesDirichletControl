module

public import NavierStokes.BoundaryDirection.Field
public import NavierStokes.Layers.SmallBasis
import Mathlib.Tactic.Positivity

/-! # Angular bounds for the finite Fourier sums of the outer field -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {A B c : ℝ}
    {ι : Type} {u : Osc} {F H : ℝ → SpaceTime d → Point d} {V : SpaceTime d → Point d}

open Classical in
def oscCost (u : Osc) := if h : Trig u then
  h.bounded.choose + h.derivative.bounded.choose else 0

theorem oscCost_nonneg (u : Osc) : 0 ≤ oscCost u := by
  unfold oscCost
  split
  · rename_i h
    exact add_nonneg h.bounded.choose_spec.1 h.derivative.bounded.choose_spec.1
  exact le_rfl

theorem oscCost_value (h : Trig u) (θ : ℝ) : ‖u θ‖ ≤ oscCost u := by
  unfold oscCost
  rw [dite_eq_left h]
  exact (h.bounded.choose_spec.2 θ).trans (le_add_of_nonneg_right h.derivative.bounded.choose_spec.1)

theorem oscCost_deriv (h : Trig u) (θ : ℝ) : ‖deriv u θ‖ ≤ oscCost u := by
  unfold oscCost
  rw [dite_eq_left h]
  exact (h.derivative.bounded.choose_spec.2 θ).trans (le_add_of_nonneg_left h.bounded.choose_spec.1)

def Angle (D : Domain d) (F : ℝ → SpaceTime d → Point d) (B : ℝ) : Prop :=
  ∀ θ, ∀ z : SpaceTime d, z.2 ∈ closure D.carrier →
    ∃ v, HasDerivAt (fun r => F r z) v θ ∧ ‖v‖ ≤ B

namespace Angle

theorem bound (h : Angle D F B) (θ) (z : SpaceTime d) (hz : z.2 ∈ closure D.carrier) :
    ‖deriv (fun r => F r z) θ‖ ≤ B := by
  obtain ⟨v,hv,hb⟩ := h θ z hz
  rwa [hv.deriv]

theorem elementary (h : Trig u) (hv : OnClosure D k V B) :
    Angle D (angular u V) (oscCost u * B) := by
  intro θ z hz
  exact ⟨_,((h.smooth.differentiable (by simp) θ).hasDerivAt.smul_const (V z)),
    (norm_smul_le _ _).trans (mul_le_mul (oscCost_deriv h θ)
      (hv z hz).base (norm_nonneg _) (oscCost_nonneg _))⟩

theorem mono (h : Angle D F A) (hle : A ≤ B) : Angle D F B := by
  intro θ z hz
  obtain ⟨v,hv,hb⟩ := h θ z hz
  exact ⟨v,hv,hb.trans hle⟩

theorem add (h : Angle D F A) (g : Angle D H B) : Angle D (F+H) (A+B) := by
  intro θ z hz
  obtain ⟨v,hv,hb⟩ := h θ z hz
  obtain ⟨w,hw,hc⟩ := g θ z hz
  exact ⟨v+w,hv.add hw,(norm_add_le _ _).trans (add_le_add hb hc)⟩

theorem smul (h : Angle D F B) (hc : ‖c‖ ≤ 1) : Angle D (c • F) B := by
  intro θ z hz
  obtain ⟨v,hv,hb⟩ := h θ z hz
  exact ⟨_,hv.const_smul c,(norm_smul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans hb)⟩

theorem sum [Fintype ι] {F : ι → ℝ → SpaceTime d → Point d} {B : ι → ℝ}
    (h : ∀ i, Angle D (F i) (B i)) : Angle D (∑ i, F i) (∑ i, B i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact fun θ _ _ => ⟨0,hasDerivAt_const θ 0,(norm_zero).le⟩
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

end Angle
end NavierStokes.BoundaryDirection
