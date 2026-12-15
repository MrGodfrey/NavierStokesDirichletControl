module

public import NavierStokes.Energy.GalerkinDynamics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.NormNum

/-!
# Integrable forcing of the Galerkin equations

Subtracting the Bochner primitive of an integrable source leaves a continuous
time-dependent quadratic field with unchanged diagonal cancellation. We recover
a unique absolutely continuous solution with the equation holding a.e.
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace NavierStokes.Energy.Galerkin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b : ℝ} {x₀ : E} {u v f : ℝ → E} {P : Dynamics E}

/-- Solution with an integrable time-dependent source. -/
structure SolvesAE (F : ℝ → E → E) (a b : ℝ) (x₀ : E) (u : ℝ → E) : Prop where
  initial : u a = x₀
  ac : AbsolutelyContinuousOnInterval u a b
  deriv : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt u (F t (u t)) t

theorem Solves.toAE (h : Solves P.field a b x₀ u) (hab : a ≤ b) (hp : P.Regular a b) :
    SolvesAE P.field a b x₀ u := by
  refine ⟨h.initial, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.path h.continuousOn)
    have hLip : LipschitzOnWith ⟨|M|, abs_nonneg M⟩ u (Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t => P.field t (u t)) h.deriv
        (fun t ht => show ‖P.field t (u t)‖ ≤ |M| from (hM t ht).trans (le_abs_self _))
    rw [← uIcc_of_le hab] at hLip
    exact hLip.absolutelyContinuousOnInterval
  · have h₁ : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have h₂ : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [h₁, h₂] with t ha hb ht
    rw [uIcc_of_le hab] at ht
    exact (h.deriv t ht).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb))

/-- A vector-valued primitive is absolutely continuous by comparison with
the scalar primitive of the norm on every disjoint family of intervals. -/
theorem primitive_ac (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, f s) a b := by
  have hnorm := hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun S hS hs => lt_of_le_of_lt ?_ (hd S hS hs)⟩
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj₁, hj₂⟩ := hS.1 j hj
  have h₁ := hf.mono_set (uIcc_subset_uIcc_left hj₁)
  have h₂ := hf.mono_set (uIcc_subset_uIcc_left hj₂)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left h₁ h₂,
    intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

variable [CompleteSpace E]

/-- Absolute continuity rules out a singular part of the derivative. -/
theorem recover_primitive (hu : AbsolutelyContinuousOnInterval u a b)
    (hf : IntervalIntegrable f volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt u (f t) t) :
    ∀ t ∈ uIcc a b, u t = u a + ∫ s in a..t, f s := by
  obtain ⟨C, hC⟩ := (hu.sub (primitive_ac hf)).const_of_ae_hasDerivAt_zero (by
    filter_upwards [hd, hf.ae_hasDerivAt_integral] with t ht hi hmem
    simpa only [sub_self] using (ht hmem).sub (hi hmem a left_mem_uIcc))
  have ha := hC a left_mem_uIcc
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero] at ha
  intro t ht
  exact sub_eq_iff_eq_add.mp ((hC t ht).trans ha.symm)

theorem SolvesAE.classical (h : SolvesAE P.field a b x₀ u) (hab : a ≤ b)
    (hp : P.Regular a b) : Solves P.field a b x₀ u := by
  have hu := h.ac.continuousOn
  rw [uIcc_of_le hab] at hu
  have hc := hp.path hu
  have hint : IntervalIntegrable (fun t => P.field t (u t)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have hEq := recover_primitive h.ac hint h.deriv
  refine ⟨h.initial, fun t ht => ?_⟩
  rw [uIcc_of_le hab] at hEq
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hti := hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht : t ∈ uIcc a b))
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) hti
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add (u a)).congr hEq (hEq t ht)

/-- A force merely integrable in time can be added to the regular coefficients. -/
theorem Dynamics.Regular.solve_forced (h : P.Regular a b) (hab : a ≤ b) (x₀ : E)
    (hc : P.Cancel a b) (hf : IntervalIntegrable f volume a b) :
    ∃ u, SolvesAE (fun t x => P.field t x + f t) a b x₀ u ∧
      ∀ v, SolvesAE (fun t x => P.field t x + f t) a b x₀ v → EqOn u v (Icc a b) := by
  let z := fun t => ∫ s in a..t, f s
  have hza : z a = 0 := intervalIntegral.integral_same
  have hz : AbsolutelyContinuousOnInterval z a b := primitive_ac hf
  have hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt z (f t) t := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem a left_mem_uIcc
  have hs := h.shift (z := z) (by rw [← uIcc_of_le hab]; exact hz.continuousOn)
  obtain ⟨w, hw, unique⟩ := hs.solve hab x₀ hc
  have hw' := hw.toAE hab hs
  refine ⟨w + z, ⟨by rw [Pi.add_apply, hw.initial, hza, add_zero], hw'.ac.add hz, ?_⟩, ?_⟩
  · filter_upwards [hw'.deriv, hd] with t hwt hzt ht
    have ht' := hwt ht
    rw [Dynamics.shift_field] at ht'
    exact ht'.add (hzt ht)
  · intro v hv
    have hv' : SolvesAE (P.shift z).field a b x₀ (v - z) := by
      refine ⟨by rw [Pi.sub_apply, hv.initial, hza, sub_zero], hv.ac.sub hz, ?_⟩
      filter_upwards [hv.deriv, hd] with t hvt hzt ht
      rw [Dynamics.shift_field, Pi.sub_apply, sub_add_cancel]
      simpa only [add_sub_cancel_right] using (hvt ht).sub (hzt ht)
    intro t ht
    rw [Pi.add_apply, unique _ (hv'.classical hab hs) ht, Pi.sub_apply, sub_add_cancel]

/-- Square integrability on the finite interval implies the integrability
needed by the primitive method. -/
theorem Dynamics.Regular.solve_L2 (h : P.Regular a b) (hab : a ≤ b) (x₀ : E)
    (hc : P.Cancel a b) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ∃ u, SolvesAE (fun t x => P.field t x + f t) a b x₀ u ∧
      ∀ v, SolvesAE (fun t x => P.field t x + f t) a b x₀ v → EqOn u v (Icc a b) := by
  have hint : IntegrableOn f (Icc a b) := hf.integrable (by norm_num)
  exact h.solve_forced hab x₀ hc ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hint.mono_set Ioc_subset_Icc_self))

end NavierStokes.Energy.Galerkin
