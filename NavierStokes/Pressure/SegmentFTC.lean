module

public import NavierStokes.Pressure.Segment

/-!
# Divergence of a segment integral

Differentiation under the integral, Fubini and the one-dimensional
fundamental theorem reduce the divergence to its two endpoint terms.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

variable {d : ℕ} (c : Point d) (r : ℝ) {f g : SpaceTime d → ℝ}
  (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)

def transport (c : Point d) (f g : SpaceTime d → ℝ) (z : SpaceTime d) (p : Param d) : ℝ :=
  fderiv ℝ (fun x => term c f g x p) z (0,p.1-c)

include hf hg

theorem transport_continuous (z : SpaceTime d) : Continuous (transport c f g z) := by
  have h : Continuous (fun p : Param d => fderiv ℝ (fun x => term c f g x p) z) :=
    (param_deriv_smooth (term_smooth c hf hg)).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact h.clm_apply (continuous_const.prodMk (continuous_fst.sub continuous_const))

theorem segment_div_integral (z : SpaceTime d) :
    divergence (segment c r f g) z = ∫ p in params c r, transport c f g z p := by
  have hi (i : Fin d) : IntegrableOn
      (fun p => fderiv ℝ (fun x => kernel c f g i x p) z (0,axis i)) (params c r) := by
    have h : Continuous (fun p : Param d => fderiv ℝ (fun x => kernel c f g i x p) z) :=
      (param_deriv_smooth (kernel_smooth c hf hg i)).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact (h.clm_apply continuous_const).continuousOn.integrableOn_compact (compact_params c r)
  unfold divergence segment
  simp_rw [fun i => param_deriv_apply (μ := volume) (compact_params c r)
    (kernel_smooth c hf hg i) z (0,axis i)]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [kernel_div c hf hg, transport]

theorem segment_ftc (z : SpaceTime d) (y : Point d) :
    (∫ s in Icc (0 : ℝ) 1, transport c f g z (y,s)) =
      term c f g z (y,0) - term c f g z (y,1) := by
  have h : Continuous (fun s => -transport c f g z (y,s)) :=
    ((transport_continuous c hf hg z).comp (continuous_const.prodMk continuous_id)).neg
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => term c f g z (y,s)) (f' := fun s => -transport c f g z (y,s))
    (fun s _ => term_translation c hf hg z y s) (h.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_neg, ← integral_Icc_eq_integral_Ioc] at H
  exact neg_injective (H.trans (neg_sub _ _).symm)

theorem segment_div (z : SpaceTime d) :
    divergence (segment c r f g) z =
      ∫ y in closedBall c r, term c f g z (y,0) - term c f g z (y,1) := by
  rw [segment_div_integral c r hf hg, Measure.volume_eq_prod (Point d) ℝ]
  rw [params, setIntegral_prod (transport c f g z)
    ((transport_continuous c hf hg z).continuousOn.integrableOn_compact (compact_params c r))]
  simp only [segment_ftc c hf hg]

end
end NavierStokes.Pressure
