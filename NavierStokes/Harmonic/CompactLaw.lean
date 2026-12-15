module

public import NavierStokes.Harmonic.CompactWork
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Resolvent profiles for the fast compact modes

The harmonic length r does not exceed δ⁴. For the injected heat term
we use the second derivative bound for its value and the third derivative
bound only for its time derivative. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {D : Domain 3} {G : Background 3} {I : Set ℝ} {S : Set (Point 3)}
    {a b h t δ B M C r : ℝ} {W : Wave D I S 2}


private theorem compact_scale (hr : r ∈ Ioc 0 (δ^4)) (hd : δ ∈ Ioc 0 1)
    (hB : 0 ≤ B) : r*(B*δ⁻¹^2) ≤ B*δ^2 := by
  have hδ := hd.1
  exact (mul_le_mul_of_nonneg_right hr.2 (by positivity :
    0 ≤ B*δ⁻¹^2)).trans_eq (by field_simp)

private theorem compact_rate (hr : r ∈ Ioc 0 (δ^4)) (hd : δ ∈ Ioc 0 1)
    (hB : 0 ≤ B) : r^2*(B*δ⁻¹^3) ≤ B*δ^2 := by
  have hδ := hd.1
  have h₁ : r ≤ δ := hr.2.trans (pow_le_of_le_one hd.1.le hd.2 (by decide))
  have h₂ : r*δ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hδ).mpr h₁
  have hr' := hr.1
  refine le_trans (le_of_eq (by ring : r^2*(B*δ⁻¹^3) =
    r*(B*δ⁻¹^2)*(r*δ⁻¹))) ?_
  exact (mul_le_of_le_one_right (by positivity) h₂).trans (compact_scale hr hd hB)

private theorem compact_slow (hr : r ∈ Ioc 0 (δ^4)) (hd : δ ∈ Ioc 0 1) (hB : 0 ≤ B)
    (hw : Three.CompactBounds 3 B δ W) :
    Slow r (4*‖spaceMap D 2‖*B*δ^2) a b (pulsePath D 2 (scalarHeat W.H)) := by
  have hv := slice_jet (D := D) (pulse_smooth 2 (scalarHeat W.H))
    ((hw.input 2 (by decide)).heat.axis_pulse 2)
  have ht := slice_jet (D := D) (pulse_smooth 2 (scalarHeat W.H))
    ((hw.input 3 le_rfl).heat.axis_pulse 2)
  have hr' := hr.1
  refine ⟨(slice_smooth D _).of_le (by simp),fun t _ => ?_,fun t _ => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (hv t).base hr'.le).trans ?_
    push_cast
    refine le_trans ?_ (compact_scale hr hd (show 0 ≤ 4*‖spaceMap D 2‖*B by positivity))
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (ht t).derivative.base (sq_nonneg r)).trans ?_
    push_cast
    refine le_trans ?_ (compact_rate hr hd (show 0 ≤ 4*‖spaceMap D 2‖*B by positivity))
    exact le_of_eq (by ring)

theorem compact_law (D : Domain 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b B δ r : ℝ} {I : Set ℝ} {S : Set (Point 3)}
      {W : Wave D I S 2}, S ⊆ D.carrier → 0 ≤ B → δ ∈ Ioc 0 1 → r ∈ Ioc 0 (δ^4) →
      Three.CompactBounds 3 B δ W →
      Profile (V := D.VGraph) (H := D.Velocity) D.massInclusion r (C*B*δ^2) a b
        (spatialPath D 2 W.smooth) ∧ Slow r (C*B*δ^2) a b (pulsePath D 2 (scalarHeat W.H)) := by
  obtain ⟨Y,hY,hy⟩ := compact_work D
  let L := ‖spaceMap D 2‖
  have hL : 0 ≤ L := norm_nonneg (spaceMap D 2)
  let C := Y+4*L
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro a b B δ r I S W hS hB hd hr hw
  have hδ := hd.1
  have hr' := hr.1
  have h₁ : r ∈ Ioc 0 1 := ⟨hr',hr.2.trans (pow_le_one₀ hδ.le hd.2)⟩
  have h₂ := compact_scale hr hd (mul_nonneg hC hB)
  have hv := slice_jet (D := D) W.smooth (hw.fullA 2 (by decide))
  refine ⟨⟨slice_smooth D W.smooth,by positivity,?_,?_⟩,?_⟩
  · intro t _ q
    refine (hy W hS hw.spatial hw.gradient hr' t q).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ h₂) (by positivity))
    apply mul_le_mul_of_nonneg_left _ hr'.le
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB)
      (by simpa using pow_le_pow_right₀ ((one_le_inv₀ hδ).mpr hd.2) (by decide : 1 ≤ 2))
      (by positivity) (mul_nonneg hC hB)
  · refine slow_of_jet (ContDiff.deriv' ((slice_smooth D W.smooth).of_le (by simp)))
      (fun t => (hv t).derivative) h₁ (le_trans ?_ h₂)
    rw [← mul_assoc L]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show L ≤ C by unfold C; linarith) hB) (by positivity)) hr'.le
  · refine (compact_slow hr hd hB hw).mono ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hY) hB) (sq_nonneg _)

end NavierStokes.Harmonic
