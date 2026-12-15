module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiating compact parameter integrals

The pointwise estimate uses the same order of derivative on the integrand
as on its integral. It applies to derivatives valued in any Banach space.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory
open scoped ContDiff

variable {E P V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure P} [IsLocallyFiniteMeasure μ] {K : Set P} {f : E → P → V}

omit [MeasurableSpace P] [BorelSpace P] in
theorem param_deriv_smooth (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun a : E × P => fderiv ℝ (fun z => f z a.2) a.1) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (a : E × P) (z : E) => f z a.2)) :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact h.fderiv contDiff_fst (by simp)

theorem param_deriv (hK : IsCompact K) (hf : ContDiff ℝ ∞ f.uncurry) :
    fderiv ℝ (fun z => ∫ p in K, f z p ∂μ) =
      fun z => ∫ p in K, fderiv ℝ (fun x => f x p) z ∂μ := by
  funext z
  exact (hasFDerivAt_integral_of_contDiffOn (f := f) (x₀ := z) Filter.univ_mem
    hK hK.measure_lt_top.ne (Subset.refl K) (hf.of_le (by simp)).contDiffOn).fderiv

theorem param_deriv_apply (hK : IsCompact K) (hf : ContDiff ℝ ∞ f.uncurry) (z e : E) :
    fderiv ℝ (fun z => ∫ p in K, f z p ∂μ) z e =
      ∫ p in K, fderiv ℝ (fun x => f x p) z e ∂μ := by
  rw [param_deriv hK hf]
  exact ContinuousLinearMap.integral_apply
    (((param_deriv_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_compact hK) _

theorem param_bound (hK : IsCompact K) (hf : ContDiff ℝ ∞ f.uncurry) (n : ℕ)
    (z : E) {C : ℝ} (h : ∀ p ∈ K, ‖iteratedFDeriv ℝ n (fun x => f x p) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun x => ∫ p in K, f x p ∂μ) z‖ ≤ C * μ.real K := by
  induction n generalizing V with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv, param_deriv hK hf]
    apply ih (f := fun x p => fderiv ℝ (fun z => f z p) x) (param_deriv_smooth hf)
    simpa only [norm_iteratedFDeriv_fderiv] using h

end
end NavierStokes.Pressure
