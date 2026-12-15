module

public import NavierStokes.Spaces.GeneralRellich
public import NavierStokes.Spaces.GeneralRellichSix
import Mathlib.Tactic.Positivity

/-!
# Compact L⁴ embedding with arbitrary boundary trace

The fourth power of the L⁴ norm is bounded by the L² norm times
the cube of the L⁶ norm. The same finite nets suffice on bounded
Sobolev sets once the radius is adjusted.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

theorem fourEmbed_interpolation (z : D.gradientGraph (Point d)) :
    ‖D.fourEmbed (Point d) hd z‖ ^ 4 ≤ ‖D.H1Embed z‖ * (D.sobolevSixConst hd * ‖z‖) ^ 3 := by
  have h := D.eLpNorm_four_le_six_two (Lp.aestronglyMeasurable z.val.fst)
  have hC := D.sobolevSixConst_nonneg hd
  have he := h.trans (mul_le_mul_left (pow_le_pow_left' (D.sobolevSixConst_bound hd z) 3) _)
  rw [← eLpNorm_congr_ae (fourEmbed_ae hd z) (p := 4),
    ← Lp.eNorm_def, ← ofReal_norm, ← Lp.eNorm_def, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at he
  rw [H1Embed_apply,mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

theorem normalEmbedFour_interpolation (Γ : Set (Point d)) (hd : d = 2 ∨ d = 3)
    (z : D.NormalGraph Γ) :
    ‖D.normalEmbedFour Γ hd z‖ ^ 4 ≤ ‖D.normalEmbed Γ z‖ * (D.sobolevSixConst hd * ‖z‖) ^ 3 :=
  D.fourEmbed_interpolation hd z.val

theorem fourEmbed_dist_pow {R : ℝ} {u v : D.gradientGraph (Point d)}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    dist (D.fourEmbed (Point d) hd u) (D.fourEmbed (Point d) hd v) ^ 4 ≤
      dist (D.H1Embed u) (D.H1Embed v) * (D.sobolevSixConst hd * (R + R)) ^ 3 := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  have hC := D.sobolevSixConst_nonneg hd
  exact (D.fourEmbed_interpolation hd (u-v)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hu hv)) hC) 3)
      (norm_nonneg _))

theorem fourEmbed_totallyBounded {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (D.fourEmbed (Point d) hd '' closedBall 0 R) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  have hC := D.sobolevSixConst_nonneg hd
  obtain ⟨δ,hδ,hs⟩ := exists_pos_mul_lt (pow_pos hε 4) ((D.sobolevSixConst hd * (R+R))^3)
  refine rellich_cover _ _ D.H1Embed (D.H1Embed_totallyBounded hR) hδ ?_
  intro u hu v hv h
  apply (pow_lt_pow_iff_left₀ dist_nonneg hε.le (by decide : (4 : ℕ) ≠ 0)).mp
  refine (D.fourEmbed_dist_pow hd (mem_closedBall_zero_iff.mp hu)
    (mem_closedBall_zero_iff.mp hv)).trans_lt ?_
  rw [mul_comm] at hs
  exact (mul_le_mul_of_nonneg_right h.le (by positivity)).trans_lt hs

theorem fourEmbed_compact :
    IsCompact (closure (D.fourEmbed (Point d) hd '' closedBall 0 1)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(D.fourEmbed_totallyBounded hd zero_le_one).closure,isClosed_closure.isComplete⟩

theorem fourEmbed_isCompactOperator : IsCompactOperator (D.fourEmbed (Point d) hd) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall
    (D.fourEmbed (Point d) hd).toLinearMap zero_lt_one).mpr (D.fourEmbed_compact hd)

theorem normalEmbedFour_isCompactOperator (Γ : Set (Point d)) (hd : d = 2 ∨ d = 3) :
    IsCompactOperator (D.normalEmbedFour Γ hd) :=
  (D.fourEmbed_isCompactOperator hd).comp_clm (D.NormalGraph Γ).subtypeL

end
end NavierStokes.Domain
