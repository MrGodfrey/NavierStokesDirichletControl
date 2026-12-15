module

public import NavierStokes.BoundaryLocal.GraphPressure

/-! # Restrict a solution driven outside the original domain, then add the correction -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {G : Background d} {a h σ R U V T : ℝ} {x : D.VGraph} {K : Set (Point d)}
    {F : NavierStokes.Force d} {w : ℝ → E.G.VGraph} {e : E.G.Path}
    {q : ℝ → D.VGraph} {s : D.Path}

theorem load_outside (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e)
    (hK : K ⊆ E.G.carrier \ closure D.carrier) (t : ℝ) :
    E.restrict (bodySlice E.G H.smooth.continuous t) = 0 := by
  apply Lp.ext
  filter_upwards [E.restrict_ae (bodySlice E.G H.smooth.continuous t),
    (bodySlice_ae E.G H.smooth.continuous t).filter_mono (ae_mono E.bulk_le),
    ae_restrict_mem D.isOpen.measurableSet,Lp.coeFn_zero (Point d) 2 D.bulk] with y hy he hm hz
  rw [hy,he,hz]
  exact image_eq_zero_of_notMem_tsupport fun hp => (hK (H.support hp).2).2 (subset_closure hm)

theorem total_momentum (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e)
    (Hq : Corrected E G a h σ x w e q s U V T) (hK : K ⊆ E.G.carrier \ closure D.carrier) :
    ∃ p : ℝ → D.Bulk ℝ, MemLp p 2 (timeMeasure a (a+h)) ∧ ∀ᵐ t ∂timeMeasure a (a+h),
      MomentumAt D G t (total E a h σ w q t).val (totalRate E a h σ w e s t) (p t) 0 := by
  obtain ⟨P,hP,h₁⟩ := momentum_of_solution H.solve
    ((bodySlice_memLp E.G H.smooth.continuous a (a+h)).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  obtain ⟨Q,hQ,h₂⟩ := momentum_of_solution Hq.solve
    ((Energy.Galerkin.continuous_memLp_two (correction_continuous
      (h := h) (σ := σ) (restricted_continuous E H))).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hp := (E.restrict (E := ℝ)).comp_memLp' hP
  have hm := (TimeBound.smul (f := E.restrict ∘ P) (a := a) (b := a+h)
    ⟨hp,le_refl ‖hp.toLp _‖⟩ (cutoff_smooth a h σ).continuous (cutoff_norm _ _ _)).mem
  refine ⟨_,hm.add hQ,?_⟩
  filter_upwards [h₁,h₂] with t ht hu
  have he := ht.restrict E
  rw [load_outside E H hK] at he
  exact he.add_cut (c := cutoff a h σ t) (e := deriv (cutoff a h σ) t) hu

end NavierStokes.Linear.Boundary
