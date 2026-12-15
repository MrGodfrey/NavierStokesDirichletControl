module

public import NavierStokes.Iteration.Follow

/-!
# Restart at a prescribed time of strong continuity

The accumulation time is fixed by the schedule. Approximate that time by
good starting times from the right to obtain its energy inequality.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace NavierStokes.Domain

variable {a b r t : ℝ} {d : ℕ} {D : Domain d} {u : D.Path}
  {f : Force d} {x : D.Velocity}

private theorem limit_start {g : ℝ → ℝ} (hg : Integrable g (timeMeasure a b))
    (ha : a ≤ r) (hr : r ≤ t) (ht : t ≤ b) :
    ContinuousOn (fun q => ∫ y in Ioc q t, g y) (Icc r t) := by
  have hi : IntegrableOn g (uIcc r t) volume := by
    rw [uIcc_of_le hr,IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hg.mono_measure (timeMeasure_mono ha ht)
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hr] at hc
  exact hc.congr fun q hq => (intervalIntegral.integral_of_le hq.2).symm

theorem LerayHopf.restart_strong (hu : D.LerayHopf x f u a b)
    (hr : r ∈ Icc a b) (hc : ContinuousWithinAt u (Icc a b) r) :
    D.LerayHopf (u r) f u r b := by
  obtain ⟨g,hg,_,he⟩ := hu.energy
  apply hu.restrictAt hr.1 le_rfl hc hg _ he
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simp
  let A := {q | q ∈ Ioo r t ∧ D.EnergyFrom u g f q b}
  have hA : r ∈ closure A := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q,hq,hE⟩ := exists_time he hr.1
      (lt_min h (lt_add_of_pos_right _ hε)) ((min_le_left _ _).trans ht.2)
    refine ⟨q,⟨⟨hq.1,hq.2.trans_le (min_le_left _ _)⟩,hE⟩,?_⟩
    rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hq.1),sub_lt_iff_lt_add']
    exact hq.2.trans_le (min_le_right _ _)
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp hA
  have hq' : Tendsto q atTop (𝓝[Icc r t] r) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall fun n => Ioo_subset_Icc_self (hq n).1⟩
  have hs : r ∈ Icc r t := left_mem_Icc.mpr h.le
  have hu' := ((hc.mono (Icc_subset_Icc hr.1 ht.2)).tendsto.comp hq').norm.pow 2
  have hd := (limit_start ((memLp_two_iff_integrable_sq_norm hg.2.1.aestronglyMeasurable).mp
    hg.2.1) hr.1 h.le ht.2 r hs).tendsto.comp hq'
  have hw := (limit_start hu.work hr.1 h.le ht.2 r hs).tendsto.comp hq'
  exact le_of_tendsto_of_tendsto ((hd.const_mul 2).const_add (‖u t‖^2))
    (hu'.add (hw.const_mul 2)) (Eventually.of_forall fun n =>
      (hq n).2 t ⟨(hq n).1.2.le,ht.2⟩)

theorem Free.restart_strong (hu : D.Free u a b)
    (hr : r ∈ Icc a b) (hc : ContinuousWithinAt u (Icc a b) r) : D.Free u r b :=
  LerayHopf.restart_strong hu hr hc

end NavierStokes.Domain
