module

public import NavierStokes.Spaces.HighBoundary
public import NavierStokes.Spaces.HighInterior

/-!
# Derivatives on the closure

The limit of the interior derivatives is the relative derivative on the
closed fluid domain. The statement works for general normed codomains.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Point d → E} {F : Point d → Point d →L[ℝ] E}

theorem hasFDerivWithinAt_closure (hx : x ∈ closure D.carrier)
    (hc : ContinuousOn f (closure D.carrier)) (hF : ContinuousOn F (closure D.carrier))
    (hd : ∀ y ∈ D.carrier, HasFDerivAt f (F y) y) :
    HasFDerivWithinAt f (F x) (closure D.carrier) x := by
  by_cases hi : x ∈ D.carrier
  · exact (hd x hi).hasFDerivWithinAt
  obtain ⟨C⟩ := flatChart_exists (D := D) (x := x) ⟨hx,by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨W,ho,hconv,hw,ht,hm,hpre⟩ := C.interior_patch hx
  let e := C.e.symm
  have hct : ContinuousOn e (closure W) := C.smooth_inv.continuousOn.mono ht
  have hmap := hm.closure_of_continuousOn hct
  have hder (z) (hz : z ∈ W) : HasFDerivAt (f ∘ e)
      ((F (e z)).comp (fderiv ℝ e z)) z :=
    (hd _ (hm hz)).comp z ((C.smooth_inv.contDiffAt
      (C.e.open_target.mem_nhds (ht (subset_closure hz)))).differentiableAt
        (by simp)).hasFDerivAt
  have hft : ContinuousOn (fderiv ℝ e) (closure W) :=
    (C.smooth_inv.continuousOn_fderiv_of_isOpen C.e.open_target (by simp)).mono ht
  have H : HasFDerivWithinAt (f ∘ e) (F x) (closure W) (C.e x) := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt) hconv ho
      (fun z hz => ((hc.comp hct hmap) z hz).mono subset_closure) ?_
    have hh := (((hF.comp hct hmap) _ hw).clm_comp (hft _ hw)).mono
      (subset_closure (s := W))
    have he : (F (e (C.e x))).comp (fderiv ℝ e (C.e x)) = F x := by
      unfold e
      rw [C.e.left_inv C.center,C.inverse_deriv.fderiv,ContinuousLinearMap.comp_id]
    refine Tendsto.congr' ?_ (show Tendsto _ _ (𝓝 (F x)) from by
      simpa only [Function.comp_apply,he] using hh.tendsto)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hder z hz).fderiv.symm
  have hp := (H.comp x C.derivative.hasFDerivWithinAt (mapsTo_preimage C.e (closure W)))
    |>.mono_of_mem_nhdsWithin hpre
  rw [ContinuousLinearMap.comp_id] at hp
  refine hp.congr_of_eventuallyEq ?_ (by simp [e,C.e.left_inv C.center])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (C.e.open_source.mem_nhds C.center)] with z hz
  simp [e,C.e.left_inv hz]

end NavierStokes.Domain
