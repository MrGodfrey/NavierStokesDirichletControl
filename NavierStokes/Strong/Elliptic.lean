module

public import NavierStokes.Strong.Shifted

/-! # Smooth elliptic representative on a regular interval

The free equation and the resolvent identity now hold at every interior
time. The representative is constructed by a shifted inverse, so no time
derivatives of a merely measurable field are required.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable {N : V →L[ℝ] H →L[ℝ] H} {x : V} {w : ℝ → V} {d g : ℝ → H}

theorem Solution.derivative (h : Solution i N a b x 0 w d g) (hab : a ≤ b) :
    d =ᵐ[timeMeasure a b] deriv (fun t => i (w t)) := by
  have hd : IntervalIntegrable d volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (h.rate.integrable (by norm_num))
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hd.ae_hasDerivAt_integral] with t ht hm
  have hp := (ht (Icc_subset_uIcc (Ioo_subset_Icc_self hm)) a left_mem_uIcc).const_add (i x)
  have he : (fun s => i (w s)) =ᶠ[𝓝 t] (fun s => i x + ∫ y in a..s, d y) := by
    filter_upwards [Icc_mem_nhds hm.1 hm.2] with s hs
    rw [intervalIntegral.integral_of_le hs.1]
    exact h.primitive s hs
  exact (hp.congr_of_eventuallyEq he).deriv.symm

theorem Solution.smooth_elliptic (h : Solution i N a b x 0 w d g)
    (hr : Relative i N) (hab : a ≤ b) (hw : ContDiffOn ℝ ∞ w (Ioo a b)) :
    ∃ G : ℝ → H, ContDiffOn ℝ ∞ G (Ioo a b) ∧ G =ᵐ[timeMeasure a b] g ∧
      ∀ t ∈ Ioo a b, ContinuousLinearMap.adjoint i (G t) = w t ∧
      G t = i (w t) - deriv (fun s => i (w s)) t - N (w t) (G t) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  obtain ⟨κ,hκ⟩ := hr.shifted_invertible ((norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab)))
  let W := fun t => i (w t)
  let P := fun t => shifted i N κ (w t)
  let F := fun t => W t - deriv W t + κ • W t
  let G := fun t => (P t).inverse (F t)
  have hi (t : ℝ) (ht : t ∈ Ioo a b) : (P t).IsInvertible := hκ _ (hM _ (Ioo_subset_Icc_self ht))
  have hc : ContDiffOn ℝ ∞ W (Ioo a b) := i.contDiff.comp_contDiffOn hw
  have hd := hc.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hF : ContDiffOn ℝ ∞ F (Ioo a b) := (hc.sub hd).add (contDiffOn_const.smul hc)
  have hP : ContDiffOn ℝ ∞ P (Ioo a b) := contDiffOn_const.add (N.contDiff.comp_contDiffOn hw)
  have hG : ContDiffOn ℝ ∞ G (Ioo a b) := by
    intro t ht
    exact ((hi t ht).contDiffAt_map_inverse.comp_contDiffWithinAt t (hP t ht)).clm_apply (hF t ht)
  have he : G =ᵐ[timeMeasure a b] g := by
    filter_upwards [h.equation,h.adjoint,h.derivative hab,ae_restrict_mem measurableSet_Ioo]
      with t he ha hd' ht
    simp only [Pi.zero_apply,zero_add,hd'] at he
    have hf : F t = P t (g t) := by
      have hh : deriv W t + g t = W t - N (w t) (g t) := he
      simp only [P,shifted,add_apply,id_apply,smul_apply,comp_apply,ha,F]
      conv_lhs => lhs; lhs; rw [show W t = deriv W t + g t + N (w t) (g t) from (eq_sub_iff_add_eq.mp hh).symm]
      unfold W
      abel
    exact (congrArg (P t).inverse hf).trans ((hi t ht).inverse_apply_self _)
  have ha : EqOn (fun t => ContinuousLinearMap.adjoint i (G t)) w (Ioo a b) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ ((ContinuousLinearMap.adjoint i).continuous.comp_continuousOn hG.continuousOn)
      hw.continuousOn (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
    filter_upwards [he,h.adjoint] with t ht ha
    rw [ht,ha]
  refine ⟨G,hG,he,fun t ht => ⟨ha ht,?_⟩⟩
  have hh : P t (G t) = F t := ((hi t ht).inverse_apply_eq.mp (show (P t).inverse (F t) = G t from rfl)).symm
  have ha' : ContinuousLinearMap.adjoint i (G t) = w t := ha ht
  simp only [P,shifted,add_apply,id_apply,smul_apply,comp_apply,ha',F,W] at hh
  exact (add_left_injective (κ • i (w t) + N (w t) (G t))) (by
    dsimp only
    rw [← add_assoc,hh]
    abel)

end NavierStokes.Strong
