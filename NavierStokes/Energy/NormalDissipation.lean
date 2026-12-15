module

public import NavierStokes.Energy.PhysicalInitial
public import NavierStokes.Control.Lift

/-!
# Unforced dissipation on the whole interval and from almost every start

A further extraction is used only to obtain strong starting values.
All endpoints on the right are retained, including the final endpoint.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace NavierStokes.Energy

variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] {a b s : ℝ} {f : ℕ → ℝ → V} {v : ℝ → V} {u : ℝ → H}
  {i : V →L[ℝ] H} {A : V →L[ℝ] G}

/-- Dissipation of an unforced path measured by the operator A. -/
def Dissipates (A : V →L[ℝ] G) (u : ℝ → H) (v : ℝ → V) (s b : ℝ) : Prop :=
  ∀ t ∈ Icc s b, ‖u t‖ ^ 2 + 2 * (∫ r in Ioc s t, ‖A (v r)‖ ^ 2) ≤ ‖u s‖ ^ 2

theorem WeakL2.dissipates_from (h : WeakL2 (timeMeasure a b) atTop f v)
    (hp : ∀ t ∈ Icc a b, ∀ z : H, Tendsto (fun n => ⟪z, i (f n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (he : ∀ n, Dissipates A (fun r => i (f n r)) (f n) s b)
    (hs : a ≤ s) (hi : Tendsto (fun n => i (f n s)) atTop (𝓝 (u s))) :
    Dissipates A u v s b := by
  intro t ht
  have hlim := (h.interval hs ht.2).energy_limit A zero_le_one
    (hp t ⟨hs.trans ht.1, ht.2⟩) (hi.norm.pow 2)
  simp only [mul_one] at hlim
  exact hlim (Eventually.of_forall fun n => he n t ht)

theorem WeakL2.dissipates_ae (h : WeakL2 (timeMeasure a b) atTop f v)
    (hp : ∀ t ∈ Icc a b, ∀ z : H, Tendsto (fun n => ⟪z, i (f n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (he : ∀ n, ∀ s ∈ Icc a b, Dissipates A (fun r => i (f n r)) (f n) s b)
    (hu : MemLp u 2 (timeMeasure a b))
    (ht : Tendsto (fun n => lpNorm (fun t => i (f n t) - u t) 2 (timeMeasure a b))
      atTop (𝓝 0)) : ∀ᵐ s ∂timeMeasure a b, Dissipates A u v s b := by
  obtain ⟨φ, hφ, hpoint⟩ := path_ae_subseq
    (fun n => (h.mem n).continuousLinearMap_comp i) hu ht
  filter_upwards [hpoint, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with s hstart hs
  exact (h.comp hφ.tendsto_atTop).dissipates_from (i := i)
    (fun t hmem z => (hp t hmem z).comp hφ.tendsto_atTop)
    (fun n => he (φ n) s (Ioo_subset_Icc_self hs)) hs.1.le hstart

omit [CompleteSpace V] [CompleteSpace G] [InnerProductSpace ℝ H] in
theorem Dissipates.mass (he : Dissipates A u v s b) (t : ℝ) (ht : t ∈ Icc s b) :
    ‖u t‖ ^ 2 ≤ ‖u s‖ ^ 2 :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht)

omit [CompleteSpace V] [CompleteSpace G] in
theorem Dissipates.strong_initial (he : Dissipates A u v a b) (hab : a ≤ b)
    (hw : ∀ z, ContinuousOn (fun t => ⟪u t, z⟫) (Icc a b)) :
    ContinuousWithinAt u (Icc a b) a := by
  refine strong_initial_of_work (p := fun _ => 0) hab (hw (u a) a (left_mem_Icc.mpr hab))
    (integrable_zero _ _ _) ?_
  intro t ht
  simpa only [integral_zero, mul_zero, add_zero] using he.mass t ht

omit [CompleteSpace V] [CompleteSpace G] in
theorem Dissipates.strong_ae (he : Dissipates A u v a b)
    (hl : ∀ᵐ s ∂timeMeasure a b, Dissipates A u v s b)
    (hw : ∀ z, ContinuousOn (fun t => ⟪u t, z⟫) (Icc a b)) :
    ∀ᵐ t ∂timeMeasure a b, ContinuousWithinAt u (Icc a b) t := by
  refine Energy.strong_ae (q := fun _ => 0) hw 0 (integrable_zero _ _ _) ?_ ?_
  · intro t ht
    simpa only [zero_mul, add_zero] using he.mass t ht
  · filter_upwards [hl] with s hs t ht
    simpa only [zero_mul, add_zero] using hs.mass t ht

end NavierStokes.Energy

namespace NavierStokes.Domain

open Energy

theorem growth_of_dissipation {d : ℕ} {D : Domain d} {V G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {A : V →L[ℝ] G} {u : D.Path} {v : ℝ → V} {b : ℝ}
    (he : Dissipates A u v 0 b) (hl : ∀ᵐ s ∂timeMeasure 0 b, Dissipates A u v s b) :
    Growth u b := by
  refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, ?_⟩
  · intro t ht
    simpa only [integral_zero, add_zero] using he.mass t ht
  · filter_upwards [hl] with s hs t ht
    simpa only [integral_zero, add_zero] using hs.mass t ht

end NavierStokes.Domain
