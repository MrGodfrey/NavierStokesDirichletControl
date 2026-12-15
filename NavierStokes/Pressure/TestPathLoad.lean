module

public import NavierStokes.Pressure.TestPathMomentum

/-!
# Continuous body forces and their power

For a jointly continuous force the time slices are strongly continuous
as bulk L² classes. This gives an L² dual load on the closed Galerkin
interval, and integrable power against an L² velocity path.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {d : ℕ} (D : Domain d) {f : Force d}

theorem bodySlice_sq (hf : Continuous f) (s t : ℝ) :
    ‖bodySlice D hf s - bodySlice D hf t‖ ^ 2 =
      ∫ x, ‖f (s,x) - f (t,x)‖ ^ 2 ∂D.bulk := by
  rw [Domain.l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (bodySlice D hf s) (bodySlice D hf t), bodySlice_ae D hf s,
    bodySlice_ae D hf t] with x he hs ht
  rw [he, Pi.sub_apply, hs, ht]

theorem bodySlice_continuous (hf : Continuous f) : Continuous (bodySlice D hf) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc : Continuous (fun s => ‖bodySlice D hf s - bodySlice D hf t‖ ^ 2) := by
    simp_rw [bodySlice_sq]
    have he : D.bulk.restrict (closure D.carrier) = D.bulk :=
      Measure.restrict_eq_self_of_ae_mem
        ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ h => subset_closure h)
    have h := continuous_parametric_integral_of_continuous (μ := D.bulk)
      (f := fun (s : ℝ) (x : Point d) => ‖f (s,x) - f (t,x)‖ ^ 2)
      (show Continuous (fun z : SpaceTime d => ‖f z - f (t,z.2)‖ ^ 2) from
        (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm.pow 2)
      D.compact_closure
    rw [he] at h
    exact h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Real.sqrt_zero, Function.comp_def] using!
    (Real.continuous_sqrt.comp hc).tendsto t

theorem bodyLoad_continuous (hf : Continuous f) : Continuous (bodyLoad D hf) :=
  (InnerProductSpace.toDual ℝ D.VGraph).continuous.comp
    (D.VAdjoint.continuous.comp (bodySlice_continuous D hf))

private theorem continuous_L2_interval {G : Type*} [NormedAddCommGroup G]
    {g : ℝ → G} (h : Continuous g) (a b : ℝ) : MemLp g 2 (volume.restrict (Icc a b)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Icc).mono hC)

theorem bodySlice_memLp (hf : Continuous f) (a b : ℝ) :
    MemLp (bodySlice D hf) 2 (volume.restrict (Icc a b)) :=
  continuous_L2_interval (bodySlice_continuous D hf) a b

theorem bodyLoad_memLp (hf : Continuous f) (a b : ℝ) :
    MemLp (bodyLoad D hf) 2 (volume.restrict (Icc a b)) :=
  continuous_L2_interval (G := D.VDual) (g := bodyLoad D hf) (bodyLoad_continuous D hf) a b

variable {D} {a b : ℝ} {u : D.Path}

theorem body_work_spatial (hf : Continuous f) (t : ℝ) (w : D.Velocity) :
    Integrable (fun x => ⟪f (t,x), w x⟫) D.bulk := by
  refine (L2.integrable_inner (𝕜 := ℝ) (bodySlice D hf t) w).congr ?_
  filter_upwards [bodySlice_ae D hf t] with x hx
  rw [hx]

theorem body_power (hf : Continuous f) (u : D.Path) (t : ℝ) :
    D.power u f t = ⟪bodySlice D hf t, u t⟫ := by
  rw [Domain.power, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bodySlice_ae D hf t] with x hx
  rw [hx]

theorem body_work_time (hf : Continuous f) (hu : MemLp u 2 (timeMeasure a b)) :
    Integrable (D.power u f) (timeMeasure a b) := by
  have h := (bodySlice_memLp D hf a b).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine (L2.integrable_inner (𝕜 := ℝ) (h.toLp _) (hu.toLp _)).congr ?_
  filter_upwards [h.coeFn_toLp, hu.coeFn_toLp] with t ht hu'
  rw [body_power hf, ht, hu']

end
end NavierStokes.Pressure
