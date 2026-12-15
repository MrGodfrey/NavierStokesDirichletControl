module

public import NavierStokes.Remainder.HardyCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing the Hardy estimate through the Sobolev graph closure -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Domain

open Observability.Heat

variable {d : ℕ} {D : Domain d} {x : Point d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Point d → E}


namespace Defining

variable (F : D.Defining)

omit [InnerProductSpace ℝ E] in
theorem ratio_measurable (u : D.Bulk E) :
    AEStronglyMeasurable (F.ratio u) D.bulk :=
  (Lp.aestronglyMeasurable u).norm.mul
    F.smooth.continuous.measurable.inv.aestronglyMeasurable

theorem ratio_compact [NeZero d] {m L : ℝ} (hm : 0 < m)
    (h : ∀ x ∈ D.carrier, m ≤ ‖gradient F.f x‖^2 + F.f x ^ 2 ∧ lap F.f x ≤ L)
    (z : D.Jet E) (hz : z ∈ D.compactJets E) :
    eLpNorm (F.ratio z.fst) 2 D.bulk ≤ ENNReal.ofReal (Real.sqrt (10*m+4*L^2)/m * ‖z‖) := by
  obtain ⟨u,hr,_,hs⟩ := hz
  have he : F.ratio z.fst =ᵐ[D.bulk] F.ratio u := by
    filter_upwards [hr.2.1] with x hx
    rw [ratio,ratio,hx]
  have hv := D.continuous_mem_bulk (F.ratio_continuous hr.1 hs)
  have hsquare : ‖hv.toLp _‖^2 = ∫ x, (F.ratio u x)^2 ∂D.bulk := by
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx,Real.norm_eq_abs,sq_abs]
  rw [eLpNorm_congr_ae he,← eLpNorm_congr_ae hv.coeFn_toLp,
    ← Lp.eNorm_def,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),hsquare,mul_comm _ (m^2)]
  exact F.ratio_integral hm h hr hs

theorem ratio_limit {C : ℝ}
    (h : ∀ z ∈ D.compactJets E, eLpNorm (F.ratio z.fst) 2 D.bulk ≤ ENNReal.ofReal (C*‖z‖))
    {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    eLpNorm (F.ratio z.fst) 2 D.bulk ≤ ENNReal.ofReal (C*‖z‖) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hv : Tendsto (fun n => (w n).fst) atTop (𝓝 z.fst) :=
    ((WithLp.continuous_fst _ _ _).tendsto z).comp ht
  obtain ⟨k,hk,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : Tendsto (fun n => ENNReal.ofReal (C*‖w (k n)‖)) atTop (𝓝 (ENNReal.ofReal (C*‖z‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (ht.comp hk.tendsto_atTop).norm)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => F.ratio (w (k n)).fst)
    (fun _ => F.ratio_measurable _) _ (F.ratio_measurable _) ?_).trans
    ((liminf_le_liminf (Eventually.of_forall fun n => h _ (hw (k n)))).trans_eq he.liminf_eq)
  filter_upwards [ha] with x hx
  exact hx.norm.mul_const _

end Defining

end NavierStokes.Domain
