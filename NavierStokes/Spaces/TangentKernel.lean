module

public import NavierStokes.Spaces.TangentLift
public import NavierStokes.Spaces.TangentialIBP
import Mathlib.Tactic.Ring

/-!
# The derivative of the scalar lifting is again an average

Integrating in the sampling variable before differentiating again avoids
second derivatives of the input and works even where the radius vanishes.
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Pressure
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain.TangentRadius

noncomputable section

variable {d : ℕ} {D : Domain d} (R : D.TangentRadius)
  {k f : Point d → ℝ}

def shift (v x y : Point d) := v + (fderiv ℝ R.r x v) • y

def correction (k : Point d → ℝ) (v x y : Point d) :=
  -(fderiv ℝ k y (R.shift v x y) + d * fderiv ℝ R.r x v * k y)

def amplitude (k : Point d → ℝ) (v x y : Point d) :=
  R.ε⁻¹ * (R.correction k v x y + k y * fderiv ℝ R.r x v)

theorem correction_smooth (hk : ContDiff ℝ ∞ k) (v : Point d) :
    ContDiff ℝ ∞ (R.correction k v).uncurry := by
  have h : ContDiff ℝ ∞ (fun p : Point d × Point d => fderiv ℝ R.r p.1 v) :=
    ((R.smooth.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_fst).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ (R.shift v).uncurry := contDiff_const.add (h.smul contDiff_snd)
  exact ((((hk.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_snd).clm_apply hs).add
    ((contDiff_const.mul h).mul (hk.comp contDiff_snd))).neg

theorem amplitude_smooth (hk : ContDiff ℝ ∞ k) (v : Point d) :
    ContDiff ℝ ∞ (R.amplitude k v).uncurry :=
  contDiff_const.mul ((R.correction_smooth hk v).add ((hk.comp contDiff_snd).mul
    (((R.smooth.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_fst).clm_apply contDiff_const)))

theorem sample_deriv (hf : ContDiff ℝ ∞ f) (x v y : Point d) :
    fderiv ℝ (fun w => R.sample (fun _ => k) f w y) x v =
      k y * fderiv ℝ f (R.phi y x) (R.shift v x y) := by
  have hp : HasFDerivAt (R.phi y)
      (ContinuousLinearMap.id ℝ _ + (fderiv ℝ R.r x).smulRight y) x :=
    (hasFDerivAt_id x).add ((R.smooth.differentiable (by simp) x).hasFDerivAt.smul_const y)
  have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp x hp).const_smul (k y)
  change fderiv ℝ (k y • (f ∘ R.phi y)) x v = _
  rw [h.fderiv]
  simp [shift,mul_add]

theorem lift_average (hk : ContDiff ℝ ∞ k) (hkc : tsupport k ⊆ ballSet d)
    (hf : ContDiff ℝ ∞ f) (v : Point d) :
    (fun x => fderiv ℝ (R.lift k f) x v) = R.average (R.amplitude k v) f := by
  funext x
  have hs := R.sample_smooth (K := fun _ => k) (hk.comp contDiff_snd) hf
  have hc : Continuous (R.correction k v x) :=
    (R.correction_smooth hk v).continuous.comp (continuous_const.prodMk continuous_id)
  have h1 := R.sample_int hc hf.continuous x
  have h2 := R.sample_int hk.continuous hf.continuous x
  rw [R.lift_deriv hk hf]
  unfold average
  rw [param_deriv_apply ballCompact hs, mul_comm (R.r x), ← integral_mul_const]
  simp_rw [R.sample_deriv hf,phi,shift]
  rw [tangent_ibp hk hkc hf x v (R.r x) (fderiv ℝ R.r x v)]
  change R.ε⁻¹ * ((∫ y in ballSet d, R.correction k v x y * f (R.phi y x)) +
    (∫ y in ballSet d, k y * f (R.phi y x)) * fderiv ℝ R.r x v) = _
  rw [← integral_mul_const,← integral_add h1 (h2.mul_const _),← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp only [sample,amplitude]; ring

end
end NavierStokes.Domain.TangentRadius
