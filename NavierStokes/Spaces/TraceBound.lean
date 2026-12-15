module

public import NavierStokes.Spaces.TraceLine
import Mathlib.Tactic.Positivity

/-!
# L² trace estimate on the wall

Integrate the one-dimensional bound on each flat base disk, compare
both measures, and sum over a finite subcover.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d}
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem WallBox.trace_estimate (B : D.WallBox) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Point d → E, ContDiff ℝ ∞ f →
      (∫ x in B.patch, ‖f x‖^2 ∂D.surface) ≤ C * ∫ x, traceEnergy f x ∂D.bulk := by
  obtain ⟨A, hA, ha⟩ := B.surface_compare
  obtain ⟨K, hK, hk⟩ := B.bulk_compare
  let c := (2 + 8*B.r^2)/B.r
  have hc : 0 ≤ c := by
    have := B.positive
    unfold c
    positivity
  refine ⟨A.toReal * (c * K.toReal), by positivity, ?_⟩
  intro f hf
  let μ := B.area.restrict B.diskSet
  let ν := μ.prod (volume.restrict (Ioc 0 B.r))
  let F := fun x => ‖f x‖^2
  have hF : Continuous F := hf.continuous.norm.pow _
  have hb : AEMeasurable B.base μ :=
    B.base_lipschitz.continuousOn.aemeasurable Metric.isClosed_closedBall.measurableSet
  have hFb : Integrable (F ∘ B.base) μ :=
    (hF.comp_continuousOn B.base_lipschitz.continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)
  have hbase : Integrable F (μ.map B.base) :=
    (integrable_map_measure hF.aestronglyMeasurable hb).mpr hFb
  have hl : AEMeasurable B.lift ν := by
    unfold ν μ
    rw [Measure.prod_restrict]
    exact B.continuousOn_lift.aemeasurable (Metric.isClosed_closedBall.measurableSet.prod measurableSet_Ioc)
  have he := (traceEnergy_integrable D hf).smul_measure hK.ne
  have hi : Integrable (traceEnergy f ∘ B.lift) ν :=
    (integrable_map_measure (traceEnergy_cont hf).aestronglyMeasurable hl).mp (he.mono_measure hk)
  have hbulk : (∫ p, traceEnergy f (B.lift p) ∂ν) ≤
      K.toReal * ∫ x, traceEnergy f x ∂D.bulk := by
    rw [← integral_map hl (traceEnergy_cont hf).aestronglyMeasurable, ← smul_eq_mul,
      ← integral_smul_measure]
    exact integral_mono_measure hk (Filter.Eventually.of_forall (traceEnergy_nonneg f)) he
  calc
    _ ≤ ∫ x, F x ∂(A • μ.map B.base) :=
      integral_mono_measure ha (Filter.Eventually.of_forall fun x => sq_nonneg _) (hbase.smul_measure hA.ne)
    _ = A.toReal * ∫ w, F (B.base w) ∂μ := by
      rw [integral_smul_measure, integral_map hb hF.aestronglyMeasurable, smul_eq_mul]
    _ ≤ A.toReal * (c * ∫ p, traceEnergy f (B.lift p) ∂ν) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      change (∫ w, (F ∘ B.base) w ∂μ) ≤ c * ∫ p, (traceEnergy f ∘ B.lift) p ∂ν
      rw [integral_prod _ hi, ← integral_const_mul]
      apply integral_mono_ae hFb (hi.integral_prod_left.const_mul c)
      exact ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet
        (fun w hw => B.line hf hw)
    _ ≤ _ := by
      rw [mul_assoc A.toReal, mul_assoc c]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbulk hc) ENNReal.toReal_nonneg

variable (D)

/-- A single constant, independent of the smooth field. -/
theorem trace_energy_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Point d → E, ContDiff ℝ ∞ f →
      (∫ x, ‖f x‖^2 ∂D.surface) ≤ C * ∫ x, traceEnergy f x ∂D.bulk := by
  classical
  obtain ⟨T,hT⟩ := D.finite_wall_boxes
  choose C hc h using fun B : D.WallBox => B.trace_estimate E
  refine ⟨∑ B ∈ T, C B, Finset.sum_nonneg (fun B _ => hc B), ?_⟩
  intro f hf
  let F := fun x => ‖f x‖^2
  have hF : Integrable F D.surface := by
    have hI : IntegrableOn F (frontier D.carrier)
        (Measure.hausdorffMeasure ((d : ℝ) - 1)) := by
      obtain ⟨M, hM⟩ := D.compact_boundary.exists_bound_of_continuousOn
        (hf.continuous.norm.pow 2).continuousOn
      let _ : IsFiniteMeasure ((Measure.hausdorffMeasure ((d : ℝ) - 1)).restrict
          (frontier D.carrier)) := isFiniteMeasure_restrict.mpr D.wall_measure_lt_top.ne
      exact (integrable_const M).mono' (hf.continuous.norm.pow 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hM)
    apply hI.smul_measure
    split
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.one_ne_top
  let G := fun B : D.WallBox => B.patch.indicator F
  have hG : ∀ B ∈ T, Integrable (G B) D.surface :=
    fun B _ => hF.indicator B.isOpen_patch.measurableSet
  calc
    _ ≤ ∫ x, ∑ B ∈ T, G B x ∂D.surface := by
      apply integral_mono_ae hF (integrable_finsetSum _ hG)
      filter_upwards [D.ae_boundary] with x hx
      obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp (hT hx)
      have hp : ∀ b ∈ T, 0 ≤ G b x :=
        fun b _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      exact (show F x = G B x from (indicator_of_mem hxB _).symm).le.trans
        (Finset.single_le_sum hp hB)
    _ ≤ _ := by
      rw [integral_finsetSum _ hG, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro B _
      unfold G
      rw [integral_indicator B.isOpen_patch.measurableSet]
      exact h B f hf

end NavierStokes.Domain
