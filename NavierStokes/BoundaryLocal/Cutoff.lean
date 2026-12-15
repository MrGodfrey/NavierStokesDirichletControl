module

public import NavierStokes.BoundaryLocal.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two time cutoffs of the linear boundary control -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

variable {a h t σ : ℝ}

def cutoff (a h σ : ℝ) : ℝ → ℝ := ramp (a+σ) σ - ramp (a+3*h/4) (h/8)

theorem cutoff_smooth (a h σ : ℝ) : ContDiff ℝ ∞ (cutoff a h σ) :=
  (ramp_smooth _ _).sub (ramp_smooth _ _)

theorem cutoff_support (hσ : 0 < σ) (hs : σ ≤ h/12) :
    tsupport (cutoff a h σ) ⊆ Icc (a+σ) (a+7*h/8) := by
  have hh : 0 < h/8 := by linarith
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra he
  rcases not_and_or.mp he with hl | hr
  · have ht' := lt_of_not_ge hl
    apply ht
    rw [cutoff,Pi.sub_apply,ramp_left hσ ht'.le,ramp_left hh (by linarith),sub_self]
  have ht' := lt_of_not_ge hr
  apply ht
  rw [cutoff,Pi.sub_apply,ramp_right hσ (by linarith),ramp_right hh (by linarith),sub_self]

theorem cutoff_derivative (a h σ t : ℝ) :
    deriv (cutoff a h σ) t =
      deriv (ramp (a+σ) σ) t - deriv (ramp (a+3*h/4) (h/8)) t :=
  ((ramp_smooth _ _).differentiable (by simp) t).hasDerivAt.sub
    ((ramp_smooth _ _).differentiable (by simp) t).hasDerivAt |>.deriv

theorem cutoff_norm (a h σ t : ℝ) : ‖cutoff a h σ t‖ ≤ 1 := by
  simp only [cutoff,Pi.sub_apply,ramp,Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _)⟩

theorem cutoff_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {σ h : ℝ}, 0 < σ → σ ≤ 1 → σ ≤ h/12 →
      ∀ a t, JetBound k (cutoff a h σ) t (C * σ⁻¹^k) := by
  obtain ⟨C,hC,hc⟩ := ramp_bound k
  refine ⟨C+C,by linarith,fun hσ hs hh a t => ?_⟩
  rw [add_mul]
  exact (hc hσ hs le_rfl (a+_) t).sub (hc hσ hs (by linarith) _ t)
    (ramp_smooth _ _).contDiffAt (ramp_smooth _ _).contDiffAt

theorem cutoff_spacetime_bound (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {σ h : ℝ}, 0 < σ → σ ≤ 1 → σ ≤ h/12 →
      ∀ a (p : SpaceTime d), JetBound k (cutoff a h σ ∘ Prod.fst) p (C * σ⁻¹^k) := by
  obtain ⟨C,hC,hc⟩ := cutoff_bound k
  refine ⟨C,hC,?_⟩
  intro σ h hσ hs hh a p j hj
  let A := ContinuousLinearMap.fst ℝ ℝ (Point d)
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z => by rw [one_mul]; exact norm_fst_le z
  change ‖iteratedFDeriv ℝ j (cutoff a h σ ∘ A) p‖ ≤ _
  rw [A.iteratedFDeriv_comp_right (cutoff_smooth _ _ _) _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ha)).trans (hc hσ hs hh a p.1 j hj))

end NavierStokes.Linear.Boundary
