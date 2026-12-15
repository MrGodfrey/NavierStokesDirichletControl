module

public import NavierStokes.BoundaryLocal.Correction
public import NavierStokes.Linear.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction is small throughout the final eighth of the control window -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Boundary Strong

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b h σ R S M : ℝ}

theorem Solution.mass_growth {y : V} {e : ℝ → H} {u : ℝ → V} {B : ℝ → V →L[ℝ] H}
    (hu : Solution i B a b y 0 u e) (hl : b-a ≤ 1)
    (hB : ∀ t ∈ Icc a b, ‖B t‖ ≤ M) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖i (u t)‖ ≤ Real.exp (M^2) * ‖i y‖ := by
  have hp := hu.mass_bound hB le_rfl ht.1 ht.2
  rw [hu.strong.initial] at hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Real.exp_nat_mul]
  refine hp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
  norm_num
  nlinarith only [mul_le_of_le_one_right (sq_nonneg M) hl,sq_nonneg M]

namespace Boundary

variable {d : ℕ} [NeZero d] {D : Domain d} {G : Background d} {x : D.VGraph}
    {w q : ℝ → D.VGraph} {e r Y : D.Path}

theorem tail (hσ : 0 < σ) (hs : σ ≤ h/12) (hh : h ≤ 1)
    (hw : Solution D.massInclusion (G.forward D) a (a+h) x 0 w e)
    (hq : Solution D.massInclusion (G.forward D) a (a+h) x (correction a h σ Y) q r)
    (hB : ∀ t ∈ Icc a (a+h), ‖G.backward D t‖ ≤ M)
    (hY : ContinuousOn Y (Icc a (a+h))) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h₁ : ∀ t ∈ Icc (a+σ) (a+2*σ), ‖D.massInclusion (w t) - Y t‖ ≤ R)
    (h₂ : ∀ t ∈ Icc (a+3*h/4) (a+7*h/8), ‖Y t‖ ≤ S)
    (t : ℝ) (ht : t ∈ Icc (a+7*h/8) (a+h)) :
    ‖D.massInclusion (q t)‖ ≤ (R+S)*Real.exp (M^2) := by
  have ho : a ≤ t := by linarith [ht.1]
  have hi := Icc_subset_Icc (le_refl a) ht.2
  obtain ⟨u,l,hu⟩ := solve D.massInclusion_compact D.massInclusion_injective
    (G.reversed_smooth D a t).continuous.continuousOn MemLp.zero ho (q t)
  have hm := hu.mass_growth (M := M) (by linarith [ht.2])
    (fun s hs => hB _ (hi (reflect_mem hs)))
  have hw' := hw.restrict le_rfl ho ht.2
  have hq' := hq.restrict le_rfl ho ht.2
  rw [hw.strong.initial] at hw'
  rw [hq.strong.initial] at hq'
  have he := (G.dual D a t).correction_bound hσ hs ht.1 hw' hu hq'
    (hY.mono hi) hR hS h₁ h₂ hm
  rw [real_inner_self_eq_norm_sq,sq,← mul_assoc] at he
  rcases (norm_nonneg (D.massInclusion (q t))).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  exact le_of_mul_le_mul_right he hz

end Boundary

end NavierStokes.Linear
