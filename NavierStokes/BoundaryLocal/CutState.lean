module

public import NavierStokes.BoundaryLocal.StrongState
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Multiplication of a strong trajectory by the boundary control cutoff -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {a h σ R : ℝ} {u : ℝ → D.gradientGraph (Point d)}
    {e : D.Path}

def cutRate (a h σ : ℝ) (u e : D.Path) : D.Path :=
  deriv (cutoff a h σ) • u + cutoff a h σ • e

theorem StrongState.cut (H : StrongState D a (a+h) u e R)
    (hσ : 0 < σ) (hs : σ ≤ h/12) (hh : h ≤ 1) :
    StrongState D a (a+h) (cutoff a h σ • u) (cutRate a h σ (D.H1Embed ∘ u) e)
      (rampCost*σ⁻¹*R + R) := by
  have ho : a ≤ a+h := by linarith
  have hR := (norm_nonneg _).trans (H.h1 a (left_mem_Icc.mpr ho))
  have hK := zero_le_one.trans rampCost_ge
  have hc := cutoff_smooth a h σ
  have hd := (hc.of_le (by simp : ∞+1 ≤ ∞)).deriv'.continuous
  have he : D.H1Embed ∘ (cutoff a h σ • u) = cutoff a h σ • (D.H1Embed ∘ u) := by
    funext t
    rw [Function.comp_apply,Pi.smul_apply',map_smul]
    rfl
  have ht : R ≤ rampCost*σ⁻¹*R + R := le_add_of_nonneg_left (by positivity)
  obtain ⟨U,hU,hu⟩ := H.h2
  refine ⟨hc.continuous.continuousOn.smul H.continuous,fun t hz => ?_,?_,?_,?_,
    cutoff a h σ • U,(hU.smul hc.continuous (cutoff_norm _ _ _)).mono ht,?_⟩
  · rw [Pi.smul_apply',norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm _ _ _ _)).trans
      ((H.h1 t hz).trans ht)
  · rw [he]
    exact (hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval.smul H.ac
  · rw [he]
    filter_upwards [H.derivative] with t hr
    rw [cutRate,Pi.add_apply,add_comm]
    exact ((hc.differentiable (by simp) t).hasDerivAt.smul hr)
  · refine TimeBound.add ?_ (H.rate.smul hc.continuous (cutoff_norm _ _ _))
    refine TimeBound.of_continuous ho (by linarith) (by positivity)
      (hd.continuousOn.smul (D.H1Embed.continuous.comp_continuousOn H.continuous)) ?_
    intro t hz
    rw [Pi.smul_apply',norm_smul]
    exact mul_le_mul (derivative_bound hσ hs hh a t)
      ((D.H1Embed_norm_le _).trans (H.h1 t hz)) (norm_nonneg _) (by positivity)
  filter_upwards [hu] with t hz
  rw [Pi.smul_apply',Pi.smul_apply',map_smul,map_smul,hz]

end NavierStokes.Linear.Boundary
