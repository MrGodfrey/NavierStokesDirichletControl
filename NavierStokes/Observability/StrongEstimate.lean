module

public import NavierStokes.Observability.AmbientEnergy
public import NavierStokes.Linear.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorbing the pressure remainder for strong adjoint solutions

The coefficient bound and spatial weight are fixed first. The small
factor in weighted maximal regularity is chosen afterwards, before
the temporal parameter and before selecting any time interval.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear

variable {w : ℝ → D.VGraph} {S : Set (Point d)} {L κ l t : ℝ}

theorem weighted_mass_nonneg (hκ : 1 ≤ κ) (ht : t ∈ Ioo 0 l) :
    0 ≤ weightedMass w κ L l t := by
  have := zero_le_one.trans (one_le_q (scale_lower hκ l) ht)
  unfold weightedMass
  positivity

private theorem absorb_small {C m r v : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hh : m ≤ C * (r + v)) (hr : r ≤ 1 / (2 * (C+1)) * m) : m ≤ 2*C*v := by
  have hp : 0 < 2 * (C+1) := by positivity
  have h : C * (1 / (2 * (C+1))) ≤ 1/2 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hs := (mul_le_mul_of_nonneg_left hr hC).trans
    ((mul_assoc C _ m).symm.trans_le (mul_le_mul_of_nonneg_right h hm))
  linarith only [hs,hh]

def Estimate (D : Domain d) (B : Background d) (S : Set (Point d)) (hS : MeasurableSet S)
    (p b κ L C : ℝ) : Prop :=
  ∀ a l, p ≤ a → a+l ≤ b → l ∈ Ioc 0 1 →
    ∀ y w e, Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion ((B.onSlab a l).backward D) 0 l y 0 w e →
    IntegrableOn (weightedMass w κ L l) (Ioc 0 l) ∧
    (∫ t in Ioc 0 l, weightedMass w κ L l t) ≤
      C * ∫ t in Ioc 0 l, ‖mask (E := Point d) D.bulk hS (D.massInclusion (w t))‖^2

set_option maxHeartbeats 800000 in
theorem estimate [NeZero d] (B : Background d) (hd : d = 2 ∨ d = 3)
    (hS : D.IsInteriorControl S) (p b : ℝ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ L : ℝ, 8 ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧
      Estimate D B S hS.2.1.measurableSet p b κ L C := by
  obtain ⟨M,hM⟩ := drift_bounds D B p b
  obtain ⟨L,hL,κ₀,hκ₀,C,hC,h⟩ := slab_estimate M hS
  obtain ⟨κ₁,hκ₁,hreg⟩ := B.weighted D hd p b (1 / (2 * (C+1))) (by positivity) L hL
  let κ := max κ₀ κ₁
  have hκ : 1 ≤ κ := (show 1 ≤ κ₀ by linarith only [hκ₀]).trans (le_max_left _ _)
  refine ⟨κ,hκ,L,hL,2*C,by positivity,?_⟩
  intro a l ha hb hl y w e hw
  obtain ⟨J,hJ,hI,hr⟩ := hreg κ (le_max_right _ _) a l ha hb hl y w e hw
  obtain ⟨F⟩ := ambient_exists hd hw
  have hB := hM a l ha hb
  have hs := hS.2.1.measurableSet
  have he := F.mass_eq hd hw hJ hB κ L
  have ho := F.obs_eq hd hw hJ hB hs
  obtain ⟨hi,hh⟩ := h (F.slab hB hd hw hJ) hl.1 (show κ₀ ≤ κ from le_max_left _ _)
    (F.bounded hd hw hJ hB) hI (F.obs_integrable hd hw hJ hB hs)
  refine ⟨hi.congr he,?_⟩
  rw [integral_congr_ae he,integral_congr_ae ho] at hh
  refine absorb_small hC ?_ hh hr
  apply integral_nonneg_of_ae
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using weighted_mass_nonneg hκ ht

end NavierStokes.Observability.Heat
