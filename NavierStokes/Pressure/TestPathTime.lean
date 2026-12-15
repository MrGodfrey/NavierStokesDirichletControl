module

public import NavierStokes.Pressure.TestPath
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time differentiation of graph tests

First differentiate against fixed spatial L² vectors. The candidate
derivative is continuous in the graph norm by the slice construction.
The fundamental theorem and injectivity of the velocity embedding then
give the strong graph derivative.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ}

theorem test_dx_dt (i : Fin d) (φ : D.Test a b) :
    Domain.dx i (Domain.dt φ) = Domain.dt (Domain.dx i φ) := by
  apply TestFunction.ext
  intro z
  change dx i (Domain.dt φ) z = Domain.dt (dx i φ) z
  have hd := (φ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have ht : ⇑(Domain.dt φ) = fun y => fderiv ℝ φ y (1,0) := funext (dt_apply φ)
  have hx : ⇑(dx i φ) = fun y => fderiv ℝ φ y (0,axis i) := funext (dx_apply i φ)
  rw [dx_apply, dt_apply, ht, hx, fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (φ.contDiff.contDiffAt.isSymmSndFDerivAt (x := z) (by simp)).eq (0,axis i) (1,0)

theorem test_time_hasDerivAt (φ : D.Test a b) (x : Point d) (t : ℝ) :
    HasDerivAt (fun s => φ (s,x)) (Domain.dt φ (t,x)) t := by
  rw [dt_apply]
  exact (φ.contDiff.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem test_moving_hasDerivAt (w : D.Velocity) (i : Fin d) (φ : D.Test a b) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, w x i * φ (s,x) ∂D.bulk)
      (∫ x, w x i * Domain.dt φ (t,x) ∂D.bulk) t := by
  let F := fun (s : ℝ) (x : Point d) => w x i * φ (s,x)
  let G := fun (s : ℝ) (x : Point d) => w x i * Domain.dt φ (s,x)
  have hf (s) : Integrable (F s) D.bulk := velocity_integrable i (coefficient φ) s w
  have hg : Integrable (G t) D.bulk := velocity_integrable i (coefficient (Domain.dt φ)) t w
  have hb : ∀ᵐ x ∂D.bulk, ∀ s ∈ (univ : Set ℝ), ‖G s x‖ ≤ ‖w x‖ * ‖coefficient (Domain.dt φ)‖ := by
    refine Eventually.of_forall fun x s _ => ?_
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le _ _) ((coefficient (Domain.dt φ)).norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  have hi := ((Lp.memLp w).integrable (by norm_num)).norm.mul_const ‖coefficient (Domain.dt φ)‖
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := t) univ_mem (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    (hf t) hg.aestronglyMeasurable hb hi (Eventually.of_forall fun x s _ =>
      (test_time_hasDerivAt φ x s).const_mul (w x i))).2

variable (X : Fin d → D.Test a b)

theorem divTest_dt (hx : divTest X = 0) : divTest (fun i => Domain.dt (X i)) = 0 := by
  have h : divTest (fun i => Domain.dt (X i)) = Domain.dt (divTest X) := by
    simp only [divTest, test_dx_dt]
    simp only [Domain.dt, map_sum]
  rw [h, hx, Domain.dt, map_zero]

theorem testVelocity_inner (w : D.Velocity) (t : ℝ) :
    ⟪w, testVelocity X t⟫ = ∑ i, ∫ x, w x i * X i (t,x) ∂D.bulk := by
  simp only [testVelocity, inner_sum, moving_inner, coefficient_apply]

variable (hx : divTest X = 0)

theorem testPath_integral (s t : ℝ) :
    (∫ r in s..t, testPath (fun i => Domain.dt (X i)) (divTest_dt X hx) r) =
      testPath X hx t - testPath X hx s := by
  let Y := testPath (fun i => Domain.dt (X i)) (divTest_dt X hx)
  have hc := testPath_continuous (fun i => Domain.dt (X i)) (divTest_dt X hx)
  apply D.VEmbed_injective
  apply ext_inner_left ℝ
  intro w
  let L : D.VGraph →L[ℝ] ℝ := (innerSL ℝ w).comp D.VEmbed
  change L (∫ r in s..t, Y r) = L (testPath X hx t - testPath X hx s)
  rw [map_sub, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable s t)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => L (testPath X hx r)) ?_ ((L.continuous.comp hc).intervalIntegrable s t)
  intro r _
  change HasDerivAt (fun q => ⟪w, testVelocity X q⟫)
    ⟪w, testVelocity (fun i => Domain.dt (X i)) r⟫ r
  simp_rw [testVelocity_inner]
  exact HasDerivAt.fun_sum fun i _ => test_moving_hasDerivAt w i (X i) r

theorem testPath_hasDerivAt (t : ℝ) : HasDerivAt (testPath X hx)
    (testPath (fun i => Domain.dt (X i)) (divTest_dt X hx) t) t := by
  have hc := testPath_continuous (fun i => Domain.dt (X i)) (divTest_dt X hx)
  let : SecondCountableTopologyEither ℝ D.VGraph := ⟨Or.inl inferInstance⟩
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (testPath X hx 0)
  convert h using 1
  funext s
  exact ((congrArg (· + testPath X hx 0) (testPath_integral X hx 0 s)).trans
    (sub_add_cancel _ _)).symm

theorem testPath_deriv :
    deriv (testPath X hx) = testPath (fun i => Domain.dt (X i)) (divTest_dt X hx) :=
  funext fun t => (testPath_hasDerivAt X hx t).deriv

theorem testPath_smooth : ContDiff ℝ ∞ (testPath X hx) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing X with
  | zero => exact contDiff_zero.mpr (testPath_continuous X hx)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, testPath_deriv]
    exact ⟨fun t => (testPath_hasDerivAt X hx t).differentiableAt, by simp, ih _ _⟩

end
end NavierStokes.Pressure
