module

public import NavierStokes.Strong.Shifted
public import NavierStokes.Remainder.SlowTime

/-! # The smooth elliptic load for a time-dependent drift and source

The shifted resolvent used for the free equation in Strong.Elliptic
also handles the full forcing after the change of clock.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Remainder.Evolution

open Strong

open scoped ContDiff
open ContinuousLinearMap

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable {N : V →L[ℝ] H →L[ℝ] H} {x : V} {w : ℝ → V} {d g f : ℝ → H} {B : ℝ → V →L[ℝ] H}

theorem smooth_elliptic (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hr : Relative i N) (hB : ContDiff ℝ ∞ B) (hforce : ContDiff ℝ ∞ f)
    (h : Evolution i N B a b x f w d g) :
    ∃ G : ℝ → H, ContDiffOn ℝ ∞ G (Ioo a b) ∧ G =ᵐ[timeMeasure a b] g ∧
      ∀ t ∈ Ioo a b, ContinuousLinearMap.adjoint i (G t) = w t ∧
      G t = f t + B t (w t) - deriv (fun s => i (w s)) t - N (w t) (G t) := by
  by_cases hab : a ≤ b
  swap
  · have hempty : Ioo a b = ∅ := Ioo_eq_empty (not_lt_of_ge (le_of_not_ge hab))
    exact ⟨g,by simp [hempty],.rfl,by simp [hempty]⟩
  have hw := time_smooth hc hi hr hB hforce h
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  obtain ⟨κ,hκ⟩ := hr.shifted_invertible ((norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab)))
  let W := fun t => i (w t)
  let P := fun t => shifted i N κ (w t)
  let F := fun t => f t + B t (w t) - deriv W t + κ • W t
  let G := fun t => (P t).inverse (F t)
  have hi (t : ℝ) (ht : t ∈ Ioo a b) : (P t).IsInvertible := hκ _ (hM _ (Ioo_subset_Icc_self ht))
  have hc : ContDiffOn ℝ ∞ W (Ioo a b) := i.contDiff.comp_contDiffOn hw
  have hd := hc.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hF : ContDiffOn ℝ ∞ F (Ioo a b) := ((hforce.contDiffOn.add
    (hB.contDiffOn.clm_apply hw)).sub hd).add (contDiffOn_const.smul hc)
  have hP : ContDiffOn ℝ ∞ P (Ioo a b) := contDiffOn_const.add (N.contDiff.comp_contDiffOn hw)
  have hG : ContDiffOn ℝ ∞ G (Ioo a b) := by
    intro t ht
    exact ((hi t ht).contDiffAt_map_inverse.comp_contDiffWithinAt t (hP t ht)).clm_apply (hF t ht)
  have he : G =ᵐ[timeMeasure a b] g := by
    filter_upwards [h.equation,h.adjoint,h.stokes.derivative hab,ae_restrict_mem measurableSet_Ioo]
      with t he ha hd' ht
    rw [← hd'.deriv] at he
    have hf : F t = P t (g t) := by
      have hh : deriv W t + g t = f t + B t (w t) - N (w t) (g t) := he
      simp only [P,shifted,add_apply,id_apply,smul_apply,comp_apply,ha,F]
      conv_lhs => lhs; lhs; rw [show f t + B t (w t) = deriv W t + g t + N (w t) (g t) from (eq_sub_iff_add_eq.mp hh).symm]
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

end NavierStokes.Remainder.Evolution
