module

public import NavierStokes.BoundaryDirection.SlowResidual
public import NavierStokes.Remainder.Bounded
public import NavierStokes.Remainder.LayerNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated estimates for a family of slow backgrounds -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Boundary Linear.Boundary.Entry Pressure Remainder

variable {d : ℕ} [NeZero d] {D : Domain d} {a b M r : ℝ} {P : Pair d}

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem slow_drift (D : Domain d) (hab : a ≤ b) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ P : Pair d,
      (∀ t ∈ Icc a b, D.SmoothSolenoidal (P.U t)) →
      (∀ t ∈ Icc a b, D.spatialBound 2 (P.U t) M) →
      TimeBound a b (P.bg.forward D) C := by
  obtain ⟨H,hH,hh⟩ := D.hardy_exists
  obtain ⟨R,hr⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  let L := max M (R*M)
  refine ⟨Real.sqrt (b-a) * driftFactor H L,?_⟩
  intro P hP hp
  have hf : 0 ≤ driftFactor H L := Real.sqrt_nonneg _
  refine TimeBound.pointwise hab hf (P.bg.forward_smooth D).continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h := hp t (Ioo_subset_Icc_self ht)
  have hv : ∀ x ∈ D.carrier, 1*‖P.bg.slice t x‖ ≤ L :=
    fun _ hx => by rw [one_mul]; exact (h.value (subset_closure hx)).trans (le_max_left ..)
  have hg : ∀ x ∈ D.carrier, 1*D.wallDist x*‖fderiv ℝ (P.bg.slice t) x‖ ≤ L := by
    intro x hx
    rw [one_mul]
    have hw := (le_abs_self _).trans (hr x (subset_closure hx))
    exact (mul_le_mul_of_nonneg_left (h.derivative hx) (D.wallDist_pos hx).le).trans
      ((mul_le_mul_of_nonneg_right hw hM).trans (le_max_right ..))
  refine ContinuousLinearMap.opNorm_le_bound _ hf fun v => ?_
  simpa only [one_mul] using forward_bound (G := P.bg) (hP t (Ioo_subset_Icc_self ht))
    one_pos le_rfl hH hh hv hg v

theorem slow_load (D : Domain d) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : NavierStokes.Force d} (h : Continuous F) {M : ℝ},
      0 ≤ M → (∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖F (t,x)‖ ≤ M) →
      TimeBound a b (bodySlice D h) (C*M) := by
  obtain ⟨C,hC,hc⟩ := D.layer_norms one_pos
  refine ⟨Real.sqrt (b-a)*C,by positivity,?_⟩
  intro F h M hM hm
  rw [mul_assoc]
  refine TimeBound.pointwise hab (by positivity) (bodySlice_continuous D h).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hv := hc one_pos hM le_rfl (u := fun x => F (t,x))
    (h.comp (continuous_const.prodMk continuous_id)) (by
      simpa only [zero_mul,add_zero] using hm t (Ioo_subset_Icc_self ht))
  rw [bodySlice,Lp.norm_toLp]
  simpa only [zero_mul,add_zero,lpNorm] using hv.1

end NavierStokes.BoundaryDirection
