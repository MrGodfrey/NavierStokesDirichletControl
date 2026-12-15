module

public import NavierStokes.Layers.CollarPrimitive

/-! # Constructing the tail primitive of a given field -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : ℝ → E → G} {z : ℝ}

def primitiveAtTop (F : ℝ → E → G) (z : ℝ) (x : E) :=
  (∫ s in Ioi 0, F s x) - ∫ s in (0:ℝ)..z, F s x

namespace DominatedProfile

variable (h : DominatedProfile F)
include h

omit [CompleteSpace G] in
theorem primitive_smooth : ContDiff ℝ ∞ (primitiveAtTop F).uncurry :=
  (h.total_smooth.comp contDiff_snd).sub h.finite_smooth

theorem primitive_deriv (z : ℝ) (x : E) :
    HasDerivAt (fun t => primitiveAtTop F t x) (-F z x) z := by
  have hc : Continuous (fun s => F s x) :=
    h.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

omit [CompleteSpace G] in
theorem primitive_eq (hz : 0 ≤ z) (x : E) :
    primitiveAtTop F z x = ∫ s in Ioi z, F s x := by
  apply sub_eq_of_eq_add'
  exact (intervalIntegral.integral_interval_add_Ioi (h.integrable x)
    ((h.integrable x).mono_set (Ioi_subset_Ioi hz))).symm

omit [CompleteSpace G] in
theorem primitive_fderiv (hz : 0 ≤ z) (x : E) :
    IntegrableOn (fun s => fderiv ℝ (F s) x) (Ioi z) ∧
    fderiv ℝ (primitiveAtTop F z) x = ∫ s in Ioi z, fderiv ℝ (F s) x := by
  have he (s : ℝ) (y : E) : fderiv ℝ (F s) y =
      fderiv ℝ F.uncurry (s,y) ∘L ContinuousLinearMap.inr ℝ ℝ E := by
    have hp : HasFDerivAt (fun w : E => (s,w)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
      (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
    exact ((h.smooth.differentiable (by simp) (s,y)).hasFDerivAt.comp
      (f := fun z => (s,z)) y hp).fderiv
  obtain ⟨g,hg,hg'⟩ := h.bound 1
  have hi := hg.mono_set (Ioi_subset_Ioi hz)
  have hb : ∀ᵐ s ∂volume.restrict (Ioi z), ∀ y ∈ (univ : Set E),
      ‖fderiv ℝ (F s) y‖ ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro y _
    rw [he]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)).trans ?_)
    simpa [norm_iteratedFDeriv_one] using hg' s (hz.trans_lt hs) y
  have hm : AEStronglyMeasurable (fun s => fderiv ℝ (F s) x) (volume.restrict (Ioi z)) := by
    simp_rw [he]
    exact (((h.smooth.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk (continuous_const (y := x)))).clm_comp continuous_const).aestronglyMeasurable
  refine ⟨hi.mono' hm (hb.mono fun _ hh => hh x (mem_univ _)),?_⟩
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (F := fun y s => F s y) (F' := fun y s => fderiv ℝ (F s) y)
    (bound := g) (univ_mem (f := 𝓝 x))
    (Eventually.of_forall fun y => ((h.integrable y).mono_set
      (Ioi_subset_Ioi hz)).aestronglyMeasurable)
    ((h.integrable x).mono_set (Ioi_subset_Ioi hz)) hm hb hi
    (Eventually.of_forall fun s y _ => ((h.smooth.comp
      ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt)
  rw [show primitiveAtTop F z = _ from funext (h.primitive_eq hz)]
  exact hd.fderiv

end DominatedProfile
end NavierStokes.Layers
