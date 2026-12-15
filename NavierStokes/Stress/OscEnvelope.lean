module

public import NavierStokes.Stress.OscPoint
public import NavierStokes.Pressure.TestPathMomentum
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers MeasureTheory

variable [NeZero d] {κ δ A B ε : ℝ}

theorem envelope_limit (hκ : 0 < κ) {x : Point d} (hx : x ∈ D.carrier) :
    Tendsto (fun δ => envelope D κ δ x) (𝓝[>] 0) (𝓝 0) := by
  have h : -κ * D.wallDist x < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) (wallDist_pos hx)
  simp only [envelope, div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg h).mpr
    tendsto_inv_nhdsGT_zero)

def squareMajorant (D : Domain d) (A B κ δ : ℝ) (x : Point d) :=
  (A * δ + B * envelope D κ δ x)^2

omit [NeZero d] in
theorem squareMajorant_int (D : Domain d) (A B κ δ : ℝ) :
    Integrable (squareMajorant D A B κ δ) D.bulk := by
  have hc : Continuous (squareMajorant D A B κ δ) := by
    exact (continuous_const.add (continuous_const.mul
      ((continuous_const.mul D.continuous_wallDist).div_const δ).rexp)).pow 2
  exact hc.continuousOn.integrableOn_compact D.compact_closure |>.mono_set subset_closure

theorem majorant_limit (D : Domain d) (hκ : 0 < κ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (fun δ => ∫ x, squareMajorant D A B κ δ x ∂D.bulk) (𝓝[>] 0) (𝓝 0) := by
  suffices Tendsto (fun δ => ∫ x, squareMajorant D A B κ δ x ∂D.bulk)
      (𝓝[>] 0) (𝓝 (∫ _ : Point d, (0 : ℝ) ∂D.bulk)) by simpa using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (A+B)^2) _ _
    (integrable_const _)
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [squareMajorant] using ((h.const_mul A).add ((envelope_limit hκ hx).const_mul B)).pow 2
  · exact Eventually.of_forall fun δ => (squareMajorant_int D A B κ δ).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
    apply ae_of_all
    intro x
    rw [squareMajorant,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (add_nonneg (mul_nonneg hA hδ.1.le)
      (mul_nonneg hB (envelope_positive D κ δ x).le))
      (add_le_add (mul_le_of_le_one_right hA hδ.2)
        (mul_le_of_le_one_right hB (envelope_bound D hκ hδ.1 x))) _

theorem small_scale (D : Domain d) (hκ : 0 < κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {R : Force d} (hR : Continuous R) (t : ℝ),
      (∀ x ∈ D.carrier, ‖R (t,x)‖ ≤ A * δ + B * envelope D κ δ x) →
      ‖Pressure.bodySlice D hR t‖ ≤ ε := by
  obtain ⟨δ,hδ,hi⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    ((majorant_limit D hκ hA hB).eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  refine ⟨δ,hδ.1,hδ.2,?_⟩
  intro R hR t h
  apply le_of_sq_le_sq _ hε.le
  rw [l2_norm_sq]
  apply le_trans _ hi.le
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (squareMajorant_int D A B κ δ)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet, Pressure.bodySlice_ae D hR t] with x hx he
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) _

end
end NavierStokes.Stress.Osc
