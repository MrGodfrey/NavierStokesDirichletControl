module

public import NavierStokes.Iteration.PrefixEnergy
import Mathlib.Tactic.Linarith

/-!
# Leray–Hopf solutions at a single accumulation time

The global gradient bound follows from the prefix energy inequalities.
Weak continuity suffices at the last endpoint by lower semicontinuity.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Iteration.Exhaust

variable {a b r : ℝ} (s : Exhaust a b)
  {d : ℕ} {D : Domain d} {u : D.Path} {f : Force d} {x : D.Velocity}

theorem next_end : Tendsto (fun n => s.time (n+1)) atTop (𝓝 b) :=
  s.ends.comp (tendsto_add_atTop_nat 1)

theorem weak (hp : ∀ n, D.WeakOn u a (s.time (n+1)))
    (hb : ∀ y : D.Velocity, ContinuousWithinAt (fun t => ⟪u t,y⟫) (Icc a b) b) :
    D.WeakOn u a b := by
  intro y t ht
  rcases ht.2.eq_or_lt with h | h
  · exact h.symm ▸ hb y
  obtain ⟨n,hn⟩ := (s.next_end.eventually (lt_mem_nhds h)).exists
  apply (hp n y t ⟨ht.1,hn.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hn)]
    with r hr hr' using ⟨hr.1,hr'⟩

theorem velocity (hw : D.WeakOn u a b)
    (hm : ∀ n, AEStronglyMeasurable u (timeMeasure a (s.time (n+1)))) :
    ∀ p, MemLp u p (timeMeasure a b) := by
  obtain ⟨M,hM⟩ := Pressure.weak_dual_bound hw
  intro p
  refine MemLp.of_bound (s.measurable hm) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [innerSL_apply_norm] using hM t (Ioo_subset_Icc_self ht)

theorem energy_limit (hw : D.WeakOn u a b)
    (hg : Integrable (fun t => ‖grad u t‖^2) (timeMeasure a b))
    (hf : Integrable (D.power u f) (timeMeasure a b))
    (hr : r ∈ Ico a b)
    (he : ∀ᶠ n in atTop, D.EnergyFrom u (grad u) f r (s.time (n+1))) :
    D.EnergyFrom u (grad u) f r b := by
  intro t ht
  rcases ht.2.eq_or_lt with h | h
  · subst t
    have htn : Tendsto (fun n => s.time (n+1)) atTop (𝓝[Icc a b] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨s.next_end,Eventually.of_forall fun n =>
        ⟨s.above _,(s.below _).le⟩⟩
    have hP : Tendsto (fun n => ⟪u (s.time (n+1)),u b⟫) atTop (𝓝 (‖u b‖^2)) := by
      simpa only [Function.comp_def,real_inner_self_eq_norm_sq] using
        (hw (u b) b (right_mem_Icc.mpr s.pos.le)).tendsto.comp htn
    have hk := ((hP.const_mul 2).sub_const (‖u b‖^2)).add ((s.integral_limit hr.1 hg).const_mul 2)
    have hl := ((s.integral_limit hr.1 hf).const_mul 2).const_add (‖u r‖^2)
    rw [show 2 * ‖u b‖^2 - ‖u b‖^2 = ‖u b‖^2 by ring] at hk
    apply le_of_tendsto_of_tendsto hk hl
    filter_upwards [he,s.next_end.eventually (lt_mem_nhds hr.2)] with n hn hn'
    refine le_trans (add_le_add_left ?_ _) (hn _ (right_mem_Icc.mpr hn'.le))
    have hn := norm_sub_sq_real (u (s.time (n+1))) (u b)
    linarith only [hn,sq_nonneg ‖u (s.time (n+1)) - u b‖]
  obtain ⟨n,hn,hn'⟩ := (he.and (s.next_end.eventually (lt_mem_nhds h))).exists
  exact hn t ⟨ht.1,hn'.le⟩

theorem lerayHopf (hf : Continuous f)
    (hp : ∀ n, D.LerayHopf x f u a (s.time (n+1)))
    (hb : ∀ y : D.Velocity, ContinuousWithinAt (fun t => ⟪u t,y⟫) (Icc a b) b) :
    D.LerayHopf x f u a b := by
  have hw := s.weak (fun n => (hp n).weak) hb
  have hu := s.velocity hw (fun n => (hp n).bounded.aestronglyMeasurable)
  have hd := s.ae (P := fun t => u t ∈ D.V) fun n => (hp n).dirichlet
  have hW := work_global hf (hu 2) (s.measurable fun n => (hp n).work.aestronglyMeasurable)
  have H := fun n => canonical_energy (hp n)
  have hg (n) := (H n).1.2.1
  have hi : Integrable (fun t => ‖grad u t‖^2) (timeMeasure a b) :=
    s.positive_integrable (fun _ => sq_nonneg _)
      (fun n => (memLp_two_iff_integrable_sq_norm (hg n).aestronglyMeasurable).mp (hg n))
      (fun n => energy_bound (s.above _) (s.below _).le (H n).2.1 hW)
  have hG : D.TimeH1 u (grad u) a b :=
    ⟨hu 2,(memLp_two_iff_integrable_sq_norm (s.measurable fun n =>
      (hg n).aestronglyMeasurable)).mpr hi,s.ae fun n => (H n).1.2.2⟩
  refine ⟨(hp 0).initial,?_,hw,?_,hu ⊤,hd,s.momentum (hu 2) hf (fun n => (hp n).momentum),
    s.ae (fun n => (hp n).spatial_work),hW,grad u,hG,?_,?_⟩
  · apply (hp 0).strong_initial.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds s.first)]
      with r hr hr' using ⟨hr.1,hr'⟩
  · intro t ht
    exact D.closure_V_subset_H (hw.mem_closure s.pos D.VSpace hd ht)
  · exact s.energy_limit hw hi hW (left_mem_Ico.mpr s.pos)
      (Eventually.of_forall fun n => (H n).2.1)
  · have hA : ∀ᵐ r ∂volume, ∀ n, r ∈ Ioo a (s.time (n+1)) →
        D.EnergyFrom u (grad u) f r (s.time (n+1)) :=
      ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Ioo).mp (H n).2.2
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hA] with r hA hr
    refine s.energy_limit hw hi hW ⟨hr.1.le,hr.2⟩ ?_
    filter_upwards [s.next_end.eventually (lt_mem_nhds hr.2)] with n hn using hA n ⟨hr.1,hn⟩

end NavierStokes.Iteration.Exhaust
