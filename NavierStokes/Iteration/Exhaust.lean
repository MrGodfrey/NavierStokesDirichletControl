module

public import NavierStokes.Equations.Join
public import NavierStokes.Equations.Forcing
public import NavierStokes.Iteration.Integral

/-!
# Finite prefixes approaching an accumulation time

Tests have support in one finite prefix. This avoids making any compatibility
choice between representatives of the pressures on the smaller intervals.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Iteration

structure Exhaust (a b : ℝ) where
  time : ℕ → ℝ
  start : time 0 = a
  inc : StrictMono time
  ends : Tendsto time atTop (𝓝 b)

namespace Exhaust

variable {a b : ℝ} (s : Exhaust a b)

theorem below (n : ℕ) : s.time n < b :=
  (s.inc (Nat.lt_succ_self n)).trans_le (ge_of_tendsto s.ends
    (eventually_atTop.mpr ⟨n+1,fun _ h => s.inc.monotone h⟩))

theorem above (n : ℕ) : a ≤ s.time n :=
  s.start.symm.le.trans (s.inc.monotone (Nat.zero_le n))

include s
theorem pos : a < b := (s.above 0).trans_lt (s.below 0)

theorem first : a < s.time 1 := (s.above 0).trans_lt (s.inc Nat.zero_lt_one)

theorem cover (r : ℝ) : (⋃ n, Ioo r (s.time (n+1))) = Ioo r b := by
  refine Subset.antisymm (iUnion_subset fun n => Ioo_subset_Ioo le_rfl (s.below _).le) ?_
  intro t ht
  obtain ⟨n,hn⟩ := (s.ends.eventually (lt_mem_nhds ht.2)).exists
  exact mem_iUnion.mpr ⟨n,ht.1,hn.trans (s.inc (Nat.lt_succ_self n))⟩

theorem mono (r : ℝ) : Monotone (fun n : ℕ => Ioo r (s.time (n+1))) :=
  fun _ _ h => Ioo_subset_Ioo le_rfl (s.inc.monotone (Nat.succ_le_succ h))

theorem ae {P : ℝ → Prop}
    (h : ∀ n, ∀ᵐ t ∂timeMeasure a (s.time (n+1)), P t) :
    ∀ᵐ t ∂timeMeasure a b, P t := by
  rw [timeMeasure,← s.cover a,ae_restrict_iUnion_iff]
  exact h

theorem measurable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (h : ∀ n, AEStronglyMeasurable g (timeMeasure a (s.time (n+1)))) :
    AEStronglyMeasurable g (timeMeasure a b) := by
  rw [timeMeasure,← s.cover a,aestronglyMeasurable_iUnion_iff]
  exact h

theorem integral_limit {g : ℝ → ℝ} {r : ℝ} (hr : a ≤ r)
    (hg : Integrable g (timeMeasure a b)) :
    Tendsto (fun n => ∫ t in Ioc r (s.time (n+1)), g t) atTop
      (𝓝 (∫ t in Ioc r b, g t)) := by
  have hi : IntegrableOn g (⋃ n, Ioo r (s.time (n+1))) := by
    rw [s.cover r]
    exact (show IntegrableOn g (Ioo a b) volume from hg).mono_set (Ioo_subset_Ioo hr le_rfl)
  have H := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) (s.mono r) hi
  rw [s.cover r] at H
  simpa only [integral_Ioc_eq_integral_Ioo] using H

include s
theorem positive_integrable {g : ℝ → ℝ} (hn : ∀ t, 0 ≤ g t)
    (hg : ∀ n, Integrable g (timeMeasure a (s.time (n+1)))) {M : ℝ}
    (hm : ∀ n, (∫ t in Ioc a (s.time (n+1)), g t) ≤ M) :
    Integrable g (timeMeasure a b) := by
  refine ⟨s.measurable fun n => (hg n).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn),timeMeasure,← s.cover a,
    setLIntegral_iUnion_of_directed _ (s.mono a).directed_le]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := M))
  rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (ae_of_all _ hn)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [timeMeasure,integral_Ioc_eq_integral_Ioo] using hm n

variable {d : ℕ} {D : Domain d} {u : D.Path} {f : Force d}

theorem momentum (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    (h : ∀ n, ∃ p : D.Pressure a (s.time (n+1)), Domain.Momentum u f p) :
    ∃ p : D.Pressure a b, Domain.Momentum u f p := by
  apply (Pressure.evolution_iff hu hf).mpr
  intro X hx
  have hS : ∀ᶠ n in atTop, ∀ i, tsupport (X i) ⊆ D.cylinder a (s.time (n+1)) := by
    apply eventually_all.mpr
    intro i
    rcases (tsupport (X i)).eq_empty_or_nonempty with he | he
    · exact Eventually.of_forall fun _ => he ▸ empty_subset _
    obtain ⟨z,hz,hm⟩ := (X i).hasCompactSupport.isCompact.exists_isMaxOn he
      continuous_fst.continuousOn
    filter_upwards [s.ends.eventually (lt_mem_nhds ((X i).tsupport_subset hz).1.2)] with n hn
    intro y hy
    have H := (X i).tsupport_subset hy
    exact ⟨⟨H.1.1,(hm hy).trans_lt (hn.trans (s.inc (Nat.lt_succ_self n)))⟩,H.2⟩
  obtain ⟨n,hn⟩ := hS.exists
  obtain ⟨p,hp⟩ := h n
  exact Pressure.vanishes_local hu hf le_rfl (s.below _).le hp X hx hn

end Exhaust

def Schedule.exhaust {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C) : Exhaust 0 s.stop :=
  ⟨s.time,s.time_zero,s.time_strictMono,s.time_tendsto⟩

end NavierStokes.Iteration
