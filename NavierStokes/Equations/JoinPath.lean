module

public import NavierStokes.Equations.Targets

/-!
# Joining time paths at a common value

The value at c comes from the first piece. Integrability and almost
everywhere statements are independent of this convention. Weak continuity
requires the two velocity values to agree at c. No agreement of the
spatial derivative or trace representatives at c is required.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {a b c t : ℝ} {E : Type*}

def joinPath (c : ℝ) (u v : ℝ → E) (t : ℝ) := if t ≤ c then u t else v t

variable {u v : ℝ → E}

theorem joinPath_left (ht : t ≤ c) : joinPath c u v t = u t := ite_eq_left ht

theorem joinPath_right (ht : c < t) : joinPath c u v t = v t := ite_eq_right (not_le.mpr ht)

theorem joinPath_right_eq (he : u c = v c) (ht : c ≤ t) : joinPath c u v t = v t := by
  rcases ht.eq_or_lt with rfl | h
  · exact (joinPath_left le_rfl).trans he
  · exact joinPath_right h

theorem joinPath_ae_left : joinPath c u v =ᵐ[timeMeasure a c] u := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := a) (b := c))] with _ ht
  exact joinPath_left ht.2.le

theorem joinPath_ae_right : joinPath c u v =ᵐ[timeMeasure c b] v := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := c) (b := b))] with _ ht
  exact joinPath_right ht.1

theorem timeMeasure_join (hac : a ≤ c) (hcb : c ≤ b) :
    timeMeasure a b = timeMeasure a c + timeMeasure c b := by
  simp only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hac hcb, Measure.restrict_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

theorem ae_join (hac : a ≤ c) (hcb : c ≤ b) {P : ℝ → Prop}
    (hl : ∀ᵐ t ∂timeMeasure a c, P t) (hr : ∀ᵐ t ∂timeMeasure c b, P t) :
    ∀ᵐ t ∂timeMeasure a b, P t := by
  rw [timeMeasure_join hac hcb]
  exact ae_add_measure_iff.mpr ⟨hl, hr⟩

theorem joinPath_ae (hac : a ≤ c) (hcb : c ≤ b) {P : ℝ → E → Prop}
    (hl : ∀ᵐ t ∂timeMeasure a c, P t (u t)) (hr : ∀ᵐ t ∂timeMeasure c b, P t (v t)) :
    ∀ᵐ t ∂timeMeasure a b, P t (joinPath c u v t) := by
  apply ae_join hac hcb
  · filter_upwards [hl, joinPath_ae_left (u := u) (v := v)] with t ht he
    rwa [he]
  · filter_upwards [hr, joinPath_ae_right (u := u) (v := v)] with t ht he
    rwa [he]

theorem joinPath_ae₂ {F : Type*} {g h : ℝ → F} (hac : a ≤ c) (hcb : c ≤ b)
    {P : ℝ → E → F → Prop}
    (hl : ∀ᵐ t ∂timeMeasure a c, P t (u t) (g t))
    (hr : ∀ᵐ t ∂timeMeasure c b, P t (v t) (h t)) :
    ∀ᵐ t ∂timeMeasure a b, P t (joinPath c u v t) (joinPath c g h t) := by
  apply ae_join hac hcb
  · filter_upwards [hl, joinPath_ae_left (u := u) (v := v),
      joinPath_ae_left (u := g) (v := h)] with t ht he he'
    rwa [he, he']
  · filter_upwards [hr, joinPath_ae_right (u := u) (v := v),
      joinPath_ae_right (u := g) (v := h)] with t ht he he'
    rwa [he, he']

theorem joinPath_memLp [NormedAddCommGroup E] {p : ENNReal} (hac : a ≤ c) (hcb : c ≤ b)
    (hu : MemLp u p (timeMeasure a c)) (hv : MemLp v p (timeMeasure c b)) :
    MemLp (joinPath c u v) p (timeMeasure a b) := by
  rw [timeMeasure_join hac hcb]
  exact (hu.ae_eq joinPath_ae_left.symm).add_measure (hv.ae_eq joinPath_ae_right.symm)

theorem joinPath_integrable [NormedAddCommGroup E] (hac : a ≤ c) (hcb : c ≤ b)
    (hu : Integrable u (timeMeasure a c)) (hv : Integrable v (timeMeasure c b)) :
    Integrable (joinPath c u v) (timeMeasure a b) := by
  rw [timeMeasure_join hac hcb]
  exact (hu.congr joinPath_ae_left.symm).add_measure (hv.congr joinPath_ae_right.symm)

theorem joinPath_continuousOn [TopologicalSpace E] (hac : a ≤ c) (hcb : c ≤ b)
    (hu : ContinuousOn u (Icc a c)) (hv : ContinuousOn v (Icc c b)) (he : u c = v c) :
    ContinuousOn (joinPath c u v) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  exact (hu.congr (fun _ hx => joinPath_left hx.2)).union_of_isClosed
    (hv.congr (fun _ hx => joinPath_right_eq he hx.1)) isClosed_Icc isClosed_Icc

theorem joinPath_initial [TopologicalSpace E] (hac : a ≤ c)
    (hu : ContinuousWithinAt u (Icc a c) a) (hv : ContinuousWithinAt v (Icc c b) c)
    (he : u c = v c) : ContinuousWithinAt (joinPath c u v) (Icc a b) a := by
  rcases hac.eq_or_lt with rfl | h
  · exact hv.congr (fun _ hx => joinPath_right_eq he hx.1) (joinPath_right_eq he le_rfl)
  · have hm : Icc a c ∈ 𝓝[Icc a b] a := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h)] with x hx hxc
      exact ⟨hx.1, le_of_lt hxc⟩
    apply (hu.mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq _ (joinPath_left hac)
    filter_upwards [hm] with _ hx
    exact joinPath_left hx.2

namespace Domain

variable {d : ℕ} {D : Domain d}

theorem WeakOn.join {u v : D.Path} (hu : D.WeakOn u a c) (hv : D.WeakOn v c b)
    (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c) :
    D.WeakOn (joinPath c u v) a b := by
  intro y
  have h := joinPath_continuousOn hac hcb (hu y) (hv y) (congrArg (fun x => ⟪x,y⟫) he)
  refine h.congr fun t _ => ?_
  unfold joinPath
  split <;> rfl

theorem TimeH1.join [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → D.Bulk E} {g h : ℝ → D.Derivs E}
    (hu : D.TimeH1 u g a c) (hv : D.TimeH1 v h c b) (hac : a ≤ c) (hcb : c ≤ b) :
    D.TimeH1 (joinPath c u v) (joinPath c g h) a b :=
  ⟨joinPath_memLp hac hcb hu.1 hv.1, joinPath_memLp hac hcb hu.2.1 hv.2.1,
    joinPath_ae₂ hac hcb (P := fun _ => D.HasGrad) hu.2.2 hv.2.2⟩

end Domain
end
end NavierStokes
