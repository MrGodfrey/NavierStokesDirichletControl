module

public import NavierStokes.Stokes.Limit

/-!
# Time calculus and spectral projection of strong solutions
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x : V} {f : ℝ → H} {w : ℝ → V} {d : ℝ → H}

namespace StrongSolution

omit [CompleteSpace H] in
theorem integrable (h : StrongSolution i a b x f w d) (hab : a ≤ b) :
    IntervalIntegrable d volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (h.rate.integrable (by norm_num))

omit [CompleteSpace H] in
theorem ac (h : StrongSolution i a b x f w d) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (i ∘ w) a b := by
  have h0 : AbsolutelyContinuousOnInterval (fun _ => i x) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  apply (h0.add (primitive_ac (h.integrable hab))).congr
  rw [uIcc_of_le hab]
  intro t ht
  rw [Pi.add_apply,intervalIntegral.integral_of_le ht.1]
  exact (h.primitive t ht).symm

theorem derivative (h : StrongSolution i a b x f w d) (hab : a ≤ b) :
    ∀ᵐ t ∂timeMeasure a b, HasDerivAt (i ∘ w) (d t) t := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(h.integrable hab).ae_hasDerivAt_integral] with t ht hm
  apply ((ht (Icc_subset_uIcc (Ioo_subset_Icc_self hm)) a left_mem_uIcc).const_add
    (i x)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hm.1 hm.2] with s hs
  rw [intervalIntegral.integral_of_le hs.1]
  exact h.primitive s hs

theorem rate_mem (h : StrongSolution i a b x f w d) (hab : a ≤ b) :
    ∀ᵐ t ∂timeMeasure a b, d t ∈ closure (range i) := by
  filter_upwards [h.derivative hab] with t ht
  apply mem_closure_of_tendsto (hasDerivAt_iff_tendsto_slope.mp ht)
  filter_upwards with s
  exact ⟨slope w t s,by simp only [slope_def_module,map_smul,map_sub,Function.comp_apply]⟩

variable [CompleteSpace V] (hc : IsCompactOperator i) (hi : Function.Injective i)

theorem form_project_test (n : ℕ) (v z : V) :
    ⟪v,projectV hc n z⟫ = ⟪projectV hc n v,z⟫ := by
  have h := projectV_orthogonal hc n v (projectV_mem hc n z)
  have k := projectV_orthogonal hc n z (projectV_mem hc n v)
  rw [inner_sub_left,sub_eq_zero] at h k
  rw [h,real_inner_comm,k.symm,real_inner_comm]

include hi in
theorem truncate (h : StrongSolution i a b x f w d) (hab : a ≤ b) (n : ℕ) :
    Approximation i a b (projectV hc n x) (projectH hc n ∘ f)
      (projectV hc n ∘ w) (projectH hc n ∘ d) := by
  have he : projectV hc n ∘ w = projectHV hc hi n ∘ (i ∘ w) :=
    funext fun t => (projectHV_embed hc hi n (w t)).symm
  refine ⟨by rw [Function.comp_apply,h.initial],?_,
    h.rate.continuousLinearMap_comp (projectH hc n),?_,?_⟩
  · rw [he]
    exact (projectHV hc hi n).lipschitzWith.comp_absolutelyContinuousOnInterval (h.ac hab)
  · rw [he]
    filter_upwards [h.derivative hab] with t ht
    have hd := (projectHV hc hi n).hasFDerivAt.comp_hasDerivAt t ht
    exact ⟨hd.differentiableAt.hasDerivAt,(congrArg i hd.deriv).trans
      (projectHV_image hc hi n _)⟩
  · filter_upwards [h.equation] with t ht z
    simp only [Function.comp_apply,form_project_test hc,project_test hc,project_compat]
    exact ht _

end StrongSolution
end NavierStokes.Stokes
