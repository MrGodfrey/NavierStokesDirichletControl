module

public import NavierStokes.Three.WallJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One gain in thickness before integrating the wall stress -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Domain.TubeWidth Layers

variable {D : Domain 3} {T : D.TubeWidth} {x : Point 3}
  {t A B κ δ : ℝ} {I J : Set ℝ} {F : SpaceTime 3 → Point 3}

def WallGradient (T : D.TubeWidth) (x : Point 3) (A : ℝ)
    (L : SpaceTime 3 →L[ℝ] Point 3) :=
  ∀ u : Point 3, ‖L (0,u)‖ ≤ A * (T.depth x * ‖u‖ + |⟪T.inward x,u⟫|)

theorem gradient_at_wall (s : T.Sample J) (ho : IsOpen I) (ht : t ∈ I)
    (hs : ContDiffOn ℝ ∞ F (I ×ˢ closure D.carrier))
    (hz : ∀ y ∈ frontier D.carrier, F (t,y) = 0)
    (h₁ : ∀ x ∈ closure D.carrier, ‖jointD D I F (t,x)‖ ≤ A)
    (h₂ : ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ 2 F (I ×ˢ closure D.carrier) (t,x)‖ ≤ A) :
    WallGradient T s.x A (jointD D I F (t,s.x)) := by
  intro u
  let y := T.foot s.x
  have hy := T.foot_mem s.tube
  let L := jointD D I F (t,y)
  have h : L (0,u) = L (0,⟪D.normal y,u⟫ • D.normal y) := by
    have hv := tangent_zero T ht hs hz hy u
    rw [wallProjection_apply] at hv
    apply sub_eq_zero.mp
    rw [← map_sub,Prod.mk_sub_mk,sub_zero]
    exact hv
  apply (norm_le_norm_sub_add _ (L (0,u))).trans
  rw [mul_add,← sub_apply,← mul_assoc]
  apply add_le_add
  · apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (normal_travel T s ho ht hs h₂) (norm_nonneg _)
  · rw [h]
    apply (L.le_opNorm _).trans
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,D.normal_unit hy,
      mul_one,T.inward_eq s.tube,inner_neg_left,abs_neg,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h₁ y (frontier_subset_closure hy)) (abs_nonneg _)

structure OuterSize (T : D.TubeWidth) (δ B : ℝ) (u : Point 3 → Point 3) : Prop where
  size : ∀ x ∈ D.carrier, ‖u x‖ ≤ B
  normal : ∀ x ∈ D.carrier ∩ T.core, |⟪T.inward x,u x⟫| ≤ B * (δ + T.depth x)

structure LayerSize (T : D.TubeWidth) (κ δ B : ℝ) (u : Point 3 → Point 3) : Prop where
  off : ∀ x ∉ T.core, u x = 0
  size : ∀ x ∈ D.carrier, ‖u x‖ ≤ B * envelope D κ δ x
  normal : ∀ x ∈ D.carrier, |⟪T.inward x,u x⟫| ≤ δ * (B * envelope D κ δ x)

def density (L : SpaceTime 3 →L[ℝ] Point 3) (u v : Point 3) : ℝ :=
  ⟪L (0,v),u+v⟫ + ⟪L (0,u),v⟫

theorem density_bound {L : SpaceTime 3 →L[ℝ] Point 3} {u v : Point 3 → Point 3}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ) (hδ : 0 < δ)
    (hx : x ∈ D.carrier ∩ T.core) (h : WallGradient T x A L)
    (hu : OuterSize T δ B u) (hv : LayerSize T κ δ B v) :
    |density L (u x) (v x)| ≤ (4 * A * B^2) * ((δ + T.depth x) * envelope D κ δ x) := by
  let e := envelope D κ δ x
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he' : e ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) Metric.infDist_nonneg) hδ.le)
  have hr := (T.depth_pos (T.core_subset hx.2) hx.1).le
  have hz : ‖u x+v x‖ ≤ B+B :=
    (norm_add_le _ _).trans (add_le_add (hu.size _ hx.1)
      ((hv.size _ hx.1).trans (mul_le_of_le_one_right hB he')))
  unfold density
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans
  have h₁ := (h (v x)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hv.size _ hx.1) hr) (hv.normal _ hx.1)) hA)
  have h₂ := (h (u x)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hu.size _ hx.1) hr) (hu.normal _ hx)) hA)
  apply (add_le_add (mul_le_mul h₁ hz (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (mul_le_mul h₂ (hv.size _ hx.1) (norm_nonneg _) ((norm_nonneg _).trans h₂))).trans
  have hh : 0 ≤ A * B^2 * δ * envelope D κ δ x :=
    mul_nonneg (by positivity) he
  linarith only [hh]

end NavierStokes.Three
