module

public import NavierStokes.BoundaryLocal.Augment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel

/-! # Differentiation of the variational equation on an open interval -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

noncomputable section

namespace NavierStokes.Linear

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {f : ℝ → H}
  {a b s t : ℝ} {w : ℝ → V} {x : V} {d : ℝ → H} {I : Set ℝ}

structure LocalForm (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (I : Set ℝ)
    (w : ℝ → V) (f : ℝ → H) : Prop where
  openSet : IsOpen I
  state : ContDiffOn ℝ ∞ w I
  source : ContDiffOn ℝ ∞ f I
  equation : ∀ t ∈ I, ∀ z : V,
    ⟪z,w t⟫ = ⟪i z,f t + B t (w t) - i (deriv w t)⟫

theorem LocalForm.mono (h : LocalForm i B I w f) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ I) :
    LocalForm i B J w f :=
  ⟨ho,h.state.mono hj,h.source.mono hj,fun t ht => h.equation t (hj ht)⟩

theorem LocalForm.diff (h : LocalForm i B I w f) (hB : ContDiff ℝ ∞ B) :
    LocalForm i B I (deriv w) (fun t => deriv f t + deriv B t (w t)) := by
  have hv := h.state.deriv_of_isOpen h.openSet (m := ∞) (by simp)
  have hg := h.source.deriv_of_isOpen h.openSet (m := ∞) (by simp)
  have hB' : ContDiff ℝ ∞ (deriv B) := (hB.of_le (by simp : ∞ + 1 ≤ ∞)).deriv'
  refine ⟨h.openSet,hv,hg.add (hB'.contDiffOn.clm_apply h.state),?_⟩
  intro t ht z
  have hn := h.openSet.mem_nhds ht
  have hw := ((h.state.differentiableOn (by simp)).differentiableAt hn).hasDerivAt
  have hf := ((h.source.differentiableOn (by simp)).differentiableAt hn).hasDerivAt
  have hd := ((hv.differentiableOn (by simp)).differentiableAt hn).hasDerivAt
  have heq : (fun s => ⟪i z,f s + B s (w s) - i (deriv w s)⟫) =ᶠ[𝓝 t]
      (fun s => ⟪z,w s⟫) := by
    filter_upwards [hn] with r hr using (h.equation r hr z).symm
  have hl := (HasDerivAt.inner ℝ (hasDerivAt_const t z) hw).congr_of_eventuallyEq heq
  have hr := HasDerivAt.inner ℝ (hasDerivAt_const t (i z))
    ((hf.add ((hB.differentiable (by simp) t).hasDerivAt.clm_apply hw)).sub
      (i.hasFDerivAt.comp_hasDerivAt _ hd))
  simpa only [inner_zero_left,add_zero,add_assoc] using hl.unique hr

theorem LocalForm.mul (h : LocalForm i B I w f) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    LocalForm i B I (χ • w)
      (fun t => χ t • f t + deriv χ t • i (w t)) := by
  have hd : ContDiff ℝ ∞ (deriv χ) := (hχ.of_le (by simp : ∞ + 1 ≤ ∞)).deriv'
  refine ⟨h.openSet,hχ.contDiffOn.smul h.state,(hχ.contDiffOn.smul h.source).add
    (hd.contDiffOn.smul (i.contDiff.comp_contDiffOn h.state)),?_⟩
  intro t ht z
  have hw := ((h.state.differentiableOn (by simp)).differentiableAt
    (h.openSet.mem_nhds ht)).hasDerivAt
  rw [Pi.smul_apply']
  rw [((hχ.differentiable (by simp) t).hasDerivAt.smul hw).deriv,
    real_inner_smul_right,h.equation t ht,← real_inner_smul_right,map_smul,map_add,
    map_smul,map_smul,smul_sub,smul_add]
  congr 1
  abel

variable [CompleteSpace H]

theorem LocalForm.solution (h : LocalForm i B I w f) (hst : Icc s t ⊆ I) :
    Solution i B s t (w s) f w (i ∘ deriv w) := by
  have hd := h.state.deriv_of_isOpen h.openSet (m := ∞) (by simp)
  have hc := i.continuous.comp_continuousOn (hd.continuousOn.mono hst)
  have hm := Energy.Galerkin.continuous_memLp_two hc
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hm
  refine ⟨rfl,h.state.continuousOn.mono hst,hm,?_,?_⟩
  · intro r hr
    have hsr : uIcc s r ⊆ Icc s t := by rw [uIcc_of_le hr.1];exact Icc_subset_Icc le_rfl hr.2
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := s) (b := r) (f := i ∘ w) (f' := i ∘ deriv w) (fun z hz =>
        i.hasFDerivAt.comp_hasDerivAt _
          (((h.state.differentiableOn (by simp)).differentiableAt
            (h.openSet.mem_nhds (hst (hsr hz)))).hasDerivAt))
      (hc.mono hsr).intervalIntegrable
    rw [intervalIntegral.integral_of_le hr.1] at he
    rw [he,Function.comp_apply,Function.comp_apply,add_sub_cancel]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr z
  rw [h.equation r (hst (Ioo_subset_Icc_self hr)),inner_sub_right,
    Function.comp_apply,sub_add_cancel,rhs]

variable [CompleteSpace V]

theorem Solution.localForm (h : Solution i B a b x f w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) : LocalForm i B (Ioo a b) w f := by
  have hw := h.forced_time_smooth hc hi hB hf
  have hd := hw.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  refine ⟨isOpen_Ioo,hw,hf.contDiffOn,fun t ht z => ?_⟩
  have he : EqOn (fun r => ⟪z,w r⟫) (fun r => ⟪i z,f r+B r (w r)-i (deriv w r)⟫)
      (Ioo a b) := by
    apply Measure.eqOn_of_ae_eq (μ := volume) _
      (continuousOn_const.inner (𝕜 := ℝ) hw.continuousOn)
      (continuousOn_const.inner (𝕜 := ℝ) ((hf.continuous.continuousOn.add
        (hB.continuous.continuousOn.clm_apply hw.continuousOn)).sub
        (i.continuous.comp_continuousOn hd.continuousOn)))
      (by rw [isOpen_Ioo.interior_eq];exact subset_closure)
    filter_upwards [h.strong.equation,h.strong.derivative (ht.1.trans ht.2).le,
      ae_restrict_mem measurableSet_Ioo] with r hr hv hm
    have hw' := ((hw.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hm)).hasDerivAt
    have hv' := hv.unique (i.hasFDerivAt.comp_hasDerivAt _ hw')
    rw [Pi.sub_apply,Function.comp_apply,inner_sub_right,← hv']
    exact eq_sub_iff_add_eq.mpr (hr z)
  exact he ht

end NavierStokes.Linear
