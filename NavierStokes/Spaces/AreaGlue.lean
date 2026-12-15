module

public import NavierStokes.Spaces.Domain
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# From local area comparisons to equality

A countable disjoint measurable refinement allows both inequalities to
be summed with the same multiplicative error. The measure and integral
may be infinite, since the error factor tends to one from above.
-/

@[expose] public section

namespace NavierStokes.Area

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem remove_factor {a b : ℝ≥0∞} (n : ℕ)
    (h : ∀ r : ℝ≥0, 1 < r → a ≤ (r : ℝ≥0∞)^n * b) : a ≤ b := by
  have ht : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)^n) (𝓝[>] 1) (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_coe.comp
      (continuous_id.pow n)).continuousWithinAt (x := (1 : ℝ≥0)) (s := Ioi 1) |>.tendsto
  have hm := ENNReal.Tendsto.mul_const (b := b) ht (Or.inl one_ne_zero)
  rw [one_mul] at hm
  exact ge_of_tendsto hm (by filter_upwards [self_mem_nhdsWithin] with r hr using h r hr)

variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {F : E → Point d} {s : Set E}

theorem glue (μ : Measure E) (ν : Measure (Point d)) (w : E → ℝ≥0∞)
    (hs : MeasurableSet s) (hf : ContinuousOn F s) (hi : InjOn F s) (C : ℝ≥0∞)
    (hl : ∀ x ∈ s, ∃ V ∈ 𝓝 x, ∀ t ⊆ V ∩ s, MeasurableSet t →
      ν (F '' t) ≤ C * (∫⁻ y in t, w y ∂μ) ∧ (∫⁻ y in t, w y ∂μ) ≤ C * ν (F '' t)) :
    ν (F '' s) ≤ C * (∫⁻ y in s, w y ∂μ) ∧ (∫⁻ y in s, w y ∂μ) ≤ C * ν (F '' s) := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  choose! V hv hl' using hl
  obtain ⟨a,ha,hc,hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => interior (V x)) (s := s) (fun y hy =>
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hv y hy)))
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨f,rfl⟩ := hc.exists_eq_range ⟨z,hz⟩
  let u n := interior (V (f n))
  let t n := disjointed u n ∩ s
  have he : s = ⋃ n, t n := by
    unfold t
    rw [← iUnion_inter, iUnion_disjointed, inter_eq_self_of_subset_right]
    simpa [u] using hcover
  have ht (n) : MeasurableSet (t n) :=
    (MeasurableSet.disjointed (fun i => isOpen_interior.measurableSet) n).inter hs
  have hd : Pairwise (fun i j => Disjoint (t i) (t j)) :=
    fun _ _ hij => Disjoint.mono inter_subset_left inter_subset_left (disjoint_disjointed _ hij)
  have hm (n) := hl' (f n) (ha (mem_range_self _)) (t n)
    (inter_subset_inter ((disjointed_subset u n).trans interior_subset) Subset.rfl) (ht n)
  have hu : (∫⁻ y in s, w y ∂μ) = ∑' n, ∫⁻ y in t n, w y ∂μ := by
    conv_lhs => rw [he]
    exact lintegral_iUnion ht hd w
  have hν : ν (F '' s) = ∑' n, ν (F '' t n) := by
    conv_lhs => rw [he, image_iUnion]
    exact measure_iUnion (fun i j hij => (hd hij).image hi inter_subset_right
      inter_subset_right) (fun n => (ht n).image_of_continuousOn_injOn
        (hf.mono inter_subset_right) (hi.mono inter_subset_right))
  rw [hu, hν, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum (fun n => (hm n).1), tsum_le_tsum (fun n => (hm n).2)⟩

end NavierStokes.Area
