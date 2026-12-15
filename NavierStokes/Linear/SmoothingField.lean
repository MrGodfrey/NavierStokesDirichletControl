module

public import NavierStokes.Linear.SmoothingTensor
public import NavierStokes.Strong.Body
import Mathlib.Tactic.Linarith

/-! # Physical force produced by the time and space averages -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Metric Pressure

variable {n : ℕ} {D : Domain n} {a b c l h σ : ℝ} {G : Background n} {S K : Set (Point n)}
    {f : ℝ → D.Velocity}

local instance compactCarrier (D : Domain n) : CompactSpace (closure D.carrier) :=
  isCompact_iff_compactSpace.mp D.compact_closure

theorem bulk_mem (D : Domain n) : ∀ᵐ x ∂D.bulk, x ∈ closure D.carrier :=
  (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => subset_closure hx

variable [NeZero n]
set_option maxHeartbeats 500000

def field (σ : ℝ) (hf : MemLp f 2 (timeMeasure a b)) : NavierStokes.Force n :=
  tensor σ (hf.toLp f)

omit [NeZero n] in
theorem field_smooth (σ : ℝ) (hf : MemLp f 2 (timeMeasure a b)) :
    ContDiff ℝ ∞ (field σ hf) := tensor_smooth (bulk_mem D) σ _

theorem field_bounds (D : Domain n) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a ≤ b → b-a ≤ 1 →
      ∀ {f : ℝ → D.Velocity} (hf : MemLp f 2 (timeMeasure a b)) {σ : ℝ}, 0 < σ →
      ∀ z, ‖iteratedFDeriv ℝ j (field σ hf) z‖ ≤ C * σ⁻¹ ^ (n+1+j) * ‖hf.toLp _‖ := by
  obtain ⟨C,hC,hb⟩ := tensor_bound (bulk_mem D) (Point n) j
  refine ⟨C,hC,fun {_ _} ha hl {_} hf {_} hσ z => ?_⟩
  simpa only [finrank_euclideanSpace_fin] using! hb ha hl (hf.toLp _) _ hσ z

omit [NeZero n] in
theorem slice_eq (σ : ℝ) (hf : MemLp f 2 (timeMeasure a b)) (t : ℝ) :
    bodySlice D (field_smooth σ hf).continuous t =
      average (bulk_mem D) σ (avg σ (hf.toLp f) t) :=
  by
    apply Lp.ext
    exact (bodySlice_ae D (field_smooth σ hf).continuous t).trans
      (average_ae (bulk_mem D) σ (avg σ (hf.toLp f) t)).symm

theorem field_norm (hσ : 0 < σ) (hf : MemLp f 2 (timeMeasure a b)) :
    ‖body D (field_smooth σ hf).continuous a b‖ ≤ ‖hf.toLp _‖ := by
  refine le_trans ?_ (average_le (time_mem a b) hσ (Measure.restrict_le_self) (hf.toLp f))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [body_ae D (field_smooth σ hf).continuous a b,
    average_ae (time_mem a b) σ (hf.toLp f)] with t ht ht'
  rw [ht,ht',slice_eq]
  exact average_le (bulk_mem D) hσ Measure.restrict_le_self _

omit [NeZero n] in
theorem spatial_eval (σ : ℝ) (x : Point n) :
    ∃ L : D.Velocity →L[ℝ] Point n, ∀ v, L v = avg σ v x := by
  let A := ContinuousLinearMap.id ℝ (Point n)
  exact ⟨evalMap (Point n) (bulk_mem D) (profile _ A σ x),
    fun v => evalMap_eq v (projected A σ) x (bulk_mem D)⟩

omit [NeZero n] in
theorem commute (hσ : 0 < σ) (hf : MemLp f 2 (timeMeasure a b)) (t : ℝ) (x : Point n) :
    field σ hf (t,x) = ∫ y, k σ (t-y) • avg σ (f y) x ∂timeMeasure a b := by
  obtain ⟨L,hL⟩ := spatial_eval (D := D) σ x
  change avg σ (avg σ (hf.toLp f) t) x = _
  rw [← hL,avg,← L.integral_comp_comm (weighted hσ (hf.toLp _) t)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [map_smul,hL,hy]

omit [NeZero n] in
theorem field_support {x : D.VGraph} (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (hσ : 0 < σ) (ht : σ ≤ h/12)
    (hc : IsClosed K) (hk : ∀ y ∈ S, closedBall y σ ⊆ K) :
    tsupport (field σ hs.mem) ⊆ Icc (a+h/4) (a+3*h/5) ×ˢ K := by
  refine closure_minimal ?_ (isClosed_Icc.prod hc)
  rintro ⟨t,z⟩ hz
  change field σ hs.mem (t,z) ≠ 0 at hz
  rw [commute hσ] at hz
  by_contra hm
  apply hz
  refine integral_eq_zero_of_ae ?_
  filter_upwards with r
  by_cases hr : r ∈ Ioo (a+h/3) (a+h/3+h/6)
  · by_cases hh : k σ (t-r) = 0
    · rw [hh,zero_smul,Pi.zero_apply]
    have hb := radius hσ hh
    rw [Real.norm_eq_abs,abs_le] at hb
    have htime : t ∈ Icc (a+h/4) (a+3*h/5) := by
      constructor <;> linarith only [hb.1,hb.2,hr.1,hr.2,ht,hσ]
    have hspace : z ∉ K := fun h => hm ⟨htime,h⟩
    have he : avg σ (f r) z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hs.space r] with y hy
      by_cases hys : y ∈ S
      · have hk0 : k σ (z-y) = 0 := by
          by_contra hh'
          apply hspace
          exact hk y hys (by rw [mem_closedBall,dist_eq_norm]; exact radius hσ hh')
        rw [hk0,zero_smul,Pi.zero_apply]
      · rw [hy hys,smul_zero,Pi.zero_apply]
    rw [he,smul_zero,Pi.zero_apply]
  · have he : avg σ (f r) z = 0 := by
      rw [hs.time r hr]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (Point n) 2 D.bulk] with y hy
      rw [hy,Pi.zero_apply,smul_zero]
    rw [he,smul_zero,Pi.zero_apply]

end Smoothing
end NavierStokes.Linear
