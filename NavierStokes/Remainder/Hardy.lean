module

public import NavierStokes.Remainder.HardyLimit
public import NavierStokes.Spaces.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hardy control by the full H¹ norm with Euclidean distance to the wall -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Domain

open Observability.Heat

variable {d : ℕ} {D : Domain d} {x : Point d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Point d → E}


def wallRatio (D : Domain d) (u : Point d → E) (x : Point d) :=
  ‖u x‖ * (D.wallDist x)⁻¹

omit [InnerProductSpace ℝ E] in
theorem wallRatio_measurable (u : D.Bulk E) :
    AEStronglyMeasurable (D.wallRatio u) D.bulk :=
  (Lp.aestronglyMeasurable u).norm.mul
    D.continuous_wallDist.measurable.inv.aestronglyMeasurable

theorem hardy_bound [NeZero d] (D : Domain d) :
    ∃ H : ℝ, 0 < H ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      ∀ z ∈ closure (D.compactJets E),
        eLpNorm (D.wallRatio z.fst) 2 D.bulk ≤ ENNReal.ofReal (H*‖z‖) := by
  obtain ⟨F⟩ := D.defining_exists
  obtain ⟨m,L,hm,h⟩ := F.hardy_constants
  obtain ⟨K,hK,hk⟩ := F.wall_dist_bound
  let C := Real.sqrt (10*m+4*L^2)/m
  have hc : 0 < C := by unfold C; positivity
  refine ⟨K*C,by positivity,?_⟩
  intro E _ _ z hz
  have hg : eLpNorm (F.ratio z.fst) 2 D.bulk ≤ ENNReal.ofReal (C*‖z‖) :=
    F.ratio_limit (F.ratio_compact hm h) hz
  refine (eLpNorm_mono_ae (g := K • F.ratio z.fst) (wallRatio_measurable _) ?_).trans ?_
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    have hd := wallDist_pos hy
    have hf := F.pos y hy
    rw [Pi.smul_apply,smul_eq_mul,wallRatio,Defining.ratio,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    rw [← div_eq_mul_inv,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ hd hf]
    linarith only [mul_le_mul_of_nonneg_left (hk y hy) (norm_nonneg (z.fst y))]
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hK.le,mul_assoc,
    ENNReal.ofReal_mul hK.le]
  exact mul_le_mul_right hg _

/-- An L² majorant which is exact after multiplication by distance. -/
def Hardy (D : Domain d) (H : ℝ) : Prop :=
  ∀ v : D.VGraph, ∃ r : D.Bulk ℝ, ‖r‖ ≤ H*‖v‖ ∧
    ∀ᵐ x ∂D.bulk, 0 ≤ r x ∧ ‖D.VEmbed v x‖ = D.wallDist x * r x

theorem hardy_exists [NeZero d] (D : Domain d) : ∃ H : ℝ, 0 < H ∧ D.Hardy H := by
  obtain ⟨H,hH,h⟩ := D.hardy_bound
  refine ⟨H,hH,fun v => ?_⟩
  have he := h (Point d) v.val v.property.1.2
  have hf : MemLp (D.wallRatio (D.VEmbed v)) 2 D.bulk := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf.toLp _,?_,?_⟩
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) he
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,hf.coeFn_toLp] with x hx hr
  have hh := wallDist_pos hx
  rw [hr,wallRatio]
  refine ⟨by positivity,?_⟩
  rw [mul_comm _ ((D.wallDist x)⁻¹),← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]

end NavierStokes.Domain
