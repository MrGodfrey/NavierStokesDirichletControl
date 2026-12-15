module

public import NavierStokes.Pressure.Recovery
public import NavierStokes.Pressure.Pairing
import Mathlib.Tactic.Ring

/-!
# Testing with a scalar time cutoff

Scalar multiplication by a function of time preserves the solenoidal
constraint. Its time derivative produces the trace pairing in the
interface argument.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Distributions

variable {d : ℕ} {D : Domain d} {a b : ℝ} {χ : ℝ → ℝ}

def scale (hχ : ContDiff ℝ ∞ χ) : D.Test a b →L[ℝ] D.Test a b :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) (hχ.comp contDiff_fst)

theorem scale_apply (hχ : ContDiff ℝ ∞ χ) (φ : D.Test a b) (z : SpaceTime d) :
    scale hχ φ z = φ z * χ z.1 := rfl

theorem fderiv_scale (hχ : ContDiff ℝ ∞ χ) (φ : D.Test a b) (z v : SpaceTime d) :
    fderiv ℝ (scale hχ φ) z v =
    φ z * (deriv χ z.1 * v.1) + χ z.1 * (fderiv ℝ φ z v) := by
  have h := ((hχ.differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  have h' := (φ.contDiff.differentiable (by simp) z).hasFDerivAt.mul h
  exact congrArg (fun L : SpaceTime d →L[ℝ] ℝ => L v) h'.fderiv

theorem scale_dx (hχ : ContDiff ℝ ∞ χ) (i : Fin d) (φ : D.Test a b) :
    Domain.dx i (scale hχ φ) = scale hχ (Domain.dx i φ) := by
  apply TestFunction.ext
  intro z
  change dx i (scale hχ φ) z = scale hχ (dx i φ) z
  rw [dx_apply,scale_apply,dx_apply,fderiv_scale]
  simp only [mul_zero,zero_mul,zero_add,mul_comm]

theorem dt_apply (φ : D.Test a b) (z : SpaceTime d) :
    Domain.dt φ z = fderiv ℝ φ z (1,0) := by
  rw [Domain.dt, TestFunction.lineDerivCLM_apply_of_le le_top]
  exact (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv

theorem scale_dt (hχ : ContDiff ℝ ∞ χ) (φ : D.Test a b) (z : SpaceTime d) :
    Domain.dt (scale hχ φ) z = φ z * deriv χ z.1 + χ z.1 * Domain.dt φ z := by
  rw [dt_apply, fderiv_scale,dt_apply, mul_one]

theorem scale_lap (hχ : ContDiff ℝ ∞ χ) (φ : D.Test a b) :
    Domain.lap (scale hχ φ) = scale hχ (Domain.lap φ) := by
  simp only [Domain.lap,scale_dx,map_sum]

theorem scale_div (hχ : ContDiff ℝ ∞ χ) (X : Fin d → D.Test a b) :
    divTest (fun i => scale hχ (X i)) = scale hχ (divTest X) := by
  simp only [divTest,scale_dx,map_sum]

variable {u : D.Path} {f : Force d}

def action (u : D.Path) (f : Force d) (X : Fin d → D.Test a b) (t : ℝ) :=
  ∑ i, ∫ x, Domain.tested u f i (X i) t x ∂D.bulk

theorem action_integrable (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    (X : Fin d → D.Test a b) : Integrable (action u f X) (timeMeasure a b) :=
  integrable_finsetSum _ fun i _ => tested_time i hu hf (X i)

theorem action_integral (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    (X : Fin d → D.Test a b) :
    (∫ t, action u f X t ∂timeMeasure a b) = ∑ i, residual i hu hf (X i) := by
  simp only [action, residual_apply]
  exact integral_finsetSum _ fun i _ => tested_time i hu hf (X i)

theorem scale_tested (hχ : ContDiff ℝ ∞ χ) (i : Fin d) (φ : D.Test a b) (t : ℝ) (x : Point d) :
    Domain.tested u f i (scale hχ φ) t x =
      χ t * Domain.tested u f i φ t x - deriv χ t * (u t x i * φ (t,x)) := by
  simp only [Domain.tested, scale_dt, scale_dx, scale_lap, scale_apply]
  have hsum : (∑ j, u t x i * u t x j * (Domain.dx j φ (t,x) * χ t)) =
      χ t * (∑ j, u t x i * u t x j * Domain.dx j φ (t,x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

theorem scale_action (hχ : ContDiff ℝ ∞ χ) (hf : Continuous f)
    (X : Fin d → D.Test a b) (t : ℝ) :
    action u f (fun i => scale hχ (X i)) t =
      χ t * action u f X t - deriv χ t * testPair u X t := by
  simp only [action, testPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := (tested_integrable i u hf (X i) t).const_mul (χ t)
  have h₂ : Integrable (fun x => deriv χ t * (u t x i * X i (t,x))) D.bulk :=
    (velocity_integrable i (coefficient (X i)) t (u t)).const_mul (deriv χ t)
  simp only [scale_tested]
  rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul]

end
end NavierStokes.Pressure
