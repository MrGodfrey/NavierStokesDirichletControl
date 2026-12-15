module

public import NavierStokes.Spaces.KernelError
public import NavierStokes.Spaces.InwardFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform row and column bounds for translated smoothing kernels

For fixed y the nonzero entries of ρ(y - Φ(x)) lie in a ball of radius
4ε around any one such x, by the lower Lipschitz bound on Φ. Comparison to
the inner ball of radius ε/2 gives the dimension-only constant 8^d.
-/

@[expose] public section

open Metric MeasureTheory Set Filter
open scoped ContDiff

namespace NavierStokes.Domain

noncomputable section

variable {ε : ℝ}

def standardBump (d : ℕ) (hε : 0 < ε) : ContDiffBump (0 : Point d) :=
  ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩

def standardKernel (d : ℕ) [NeZero d] (hε : 0 < ε) : Kernel d :=
  let b := standardBump d hε
  ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed⟩

variable {d : ℕ} (D : Domain d) {Φ : Point d → Point d}

theorem schur_column (k : Kernel d) (z : Point d) : (∫ y, k.weight (y-z)) = 1 := by
  rw [integral_sub_right_eq_self, k.mass]

theorem schur_column_bulk (k : Kernel d) (z : Point d) :
    (∫ y, k.weight (y-z) ∂D.bulk) ≤ 1 :=
  (setIntegral_le_integral (k.integrable_weight.comp_sub_right z)
    (Eventually.of_forall fun _ => k.nonneg _)).trans_eq (schur_column k z)

theorem schur_ball_ratio (x : Point d) (hε : 0 < ε) :
    volume.real (closedBall x (4*ε)) * (1 / volume.real (closedBall (0 : Point d) (ε/2))) =
      8 ^ d := by
  have he : volume.real (closedBall x (4*ε)) =
      8 ^ d * volume.real (closedBall (0 : Point d) (ε/2)) := by
    rw [Measure.addHaar_real_closedBall _ _ (by positivity), Measure.addHaar_real_closedBall
      _ _ (half_pos hε).le, finrank_euclideanSpace_fin,
      show (4:ℝ)*ε = 8*(ε/2) by ring, mul_pow, mul_assoc]
  have hp : 0 < volume.real (closedBall (0 : Point d) (ε/2)) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ (half_pos hε)).ne' measure_closedBall_lt_top.ne
  rw [he, mul_assoc, one_div, mul_inv_cancel₀ hp.ne', mul_one]

variable [NeZero d]

theorem standardKernel_support (hε : 0 < ε) :
    tsupport (standardKernel d hε).weight = closedBall (0 : Point d) ε :=
  (standardBump d hε).tsupport_normed_eq

theorem schur_radius (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) {x z y : Point d}
    (hx : (standardKernel d hε).weight (y - Φ x) ≠ 0)
    (hz : (standardKernel d hε).weight (y - Φ z) ≠ 0) :
    x ∈ closedBall z (4*ε) := by
  have h (w) (hw : (standardKernel d hε).weight (y - Φ w) ≠ 0) : dist y (Φ w) ≤ ε := by
    have hm := subset_tsupport _ hw
    rw [standardKernel_support, mem_closedBall, dist_zero_right] at hm
    rwa [dist_eq_norm]
  have hl : dist x z ≤ 2 * dist (Φ x) (Φ z) := by simpa using ha.le_mul_dist x z
  rw [mem_closedBall]
  linarith only [hl, dist_triangle_left (Φ x) (Φ z) y, h x hx, h z hz,
    dist_comm y (Φ x), dist_comm y (Φ z)]

theorem schur_row (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε)
    (y : Point d) :
    (∫ x, (standardKernel d hε).weight (y - Φ x) ∂D.bulk) ≤ 8 ^ d := by
  let f := fun x => (standardKernel d hε).weight (y - Φ x)
  change (∫ x, f x ∂D.bulk) ≤ _
  by_cases hn : ∃ z, f z ≠ 0
  · obtain ⟨z,hz⟩ := hn
    let B := closedBall z (4*ε)
    have hc : Continuous f :=
      (standardKernel d hε).smooth.continuous.comp (continuous_const.sub hΦ)
    have hi : IntegrableOn f B volume := hc.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
    have hoff : ∀ x ∉ B, f x = 0 := fun x hx => by
      by_contra he
      exact hx (schur_radius ha hε he hz)
    have he : (∫ x in B, f x) = ∫ x, f x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hoff
    have hit : Integrable f volume := (integrableOn_iff_integrable_of_support_subset
      (show Function.support f ⊆ B from fun x hx => schur_radius ha hε hx hz)).mp hi
    apply (setIntegral_le_integral (s := D.carrier) hit
      (Eventually.of_forall fun _ => (standardKernel d hε).nonneg _)).trans
    rw [← he]
    let C := 1 / volume.real (closedBall (0 : Point d) (ε/2))
    have hle : (∫ x in B, f x) ≤ ∫ _ in B, C :=
      setIntegral_mono_on hi (integrableOn_const measure_closedBall_lt_top.ne)
        measurableSet_closedBall (fun _ _ =>
          (standardBump d hε).normed_le_div_measure_closedBall_rIn volume _)
    rw [setIntegral_const, smul_eq_mul] at hle
    exact hle.trans_eq (schur_ball_ratio z hε)
  · push Not at hn
    simp only [hn, integral_zero]
    positivity

end
end NavierStokes.Domain
