module

public import NavierStokes.Linear.SmoothingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One compact spatial support for all the smooth controls -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

variable {n : ℕ} [NeZero n] {D : Domain n} {a b c s h σ : ℝ}
    {G : Background n} {S K : Set (Point n)} {f : ℝ → D.Velocity}


open Metric

theorem UniformSupport.interior {p q : ℝ} {Q : Set (Point n)}
    (hw : UniformSupport D G S p q)
    (hc : IsCompact (closure S)) (ho : IsOpen Q) (hi : closure S ⊆ Q) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ Q ∧
    ∃ c C : ℝ, c ∈ Ioc 0 (1/12) ∧ 1 ≤ C ∧
      ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∀ σ : ℝ, 0 < σ → σ ≤ c*h →
      ∃ F w d, SmoothControl D G K a h x σ (Real.exp (C*(h^4)⁻¹) * ‖x‖) F w d := by
  obtain ⟨δ,hδ,ht⟩ := hc.exists_cthickening_subset_open ho hi
  obtain ⟨C,hC,hs⟩ := hw.smooth
  have hm : 0 < min δ (1/12) := lt_min hδ (by norm_num)
  refine ⟨cthickening δ (closure S),hc.cthickening,ht,min δ (1/12),C,
    ⟨hm,min_le_right _ _⟩,hC,fun a h ha hb hh x σ hσ hr => ?_⟩
  have hu := hr.trans (mul_le_of_le_one_right hm.le hh.2)
  have hl : σ ≤ h/12 := by
    linarith only [hr,mul_le_mul_of_nonneg_right (min_le_right δ (1/12)) hh.1.le]
  have h1 : σ ≤ 1 := by linarith [hh.2]
  refine hs a h ha hb hh x σ hσ hl _ hc.cthickening.isClosed (fun y hy z hz => ?_)
  exact mem_cthickening_of_dist_le _ _ _ _ (subset_closure hy)
    ((mem_closedBall.mp hz).trans ((pow_le_of_le_one hσ.le h1 (by decide : 2 ≠ 0)).trans
      (hu.trans (min_le_left _ _))))

theorem Observes.interior {p q κ L R : ℝ} {Q : Set (Point n)}
    (hw : Observes D G S p q κ L R)
    (hS : MeasurableSet S) (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hR : 0 ≤ R)
    (hc : IsCompact (closure S)) (ho : IsOpen Q) (hi : closure S ⊆ Q) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ Q ∧
    ∃ c C : ℝ, c ∈ Ioc 0 (1/12) ∧ 1 ≤ C ∧
      ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∀ σ : ℝ, 0 < σ → σ ≤ c*h →
      ∃ F w d, SmoothControl D G K a h x σ (Real.exp (C*(h^4)⁻¹) * ‖x‖) F w d :=
  (hw.uniformSupport hS hκ hL hR).interior hc ho hi

end NavierStokes.Linear
