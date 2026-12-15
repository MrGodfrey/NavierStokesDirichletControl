module

public import NavierStokes.Pressure.TestPathTime
import Mathlib.Tactic.Ring

/-!
# Spatial terms of the graph equation

Restrict spacetime tests to the spatial open set for weak integration by
parts. Antisymmetry of convection puts its spatial derivative on the test.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped Distributions ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ}

def spatialTest (φ : D.Test a b) (t : ℝ) : 𝓓(D.region, ℝ) := by
  have hk := φ.hasCompactSupport.isCompact.image continuous_snd
  have hs : tsupport (fun x => φ (t,x)) ⊆ Prod.snd '' tsupport φ :=
    closure_minimal (fun x hx => ⟨(t,x), subset_closure hx, rfl⟩) hk.isClosed
  refine ⟨fun x => φ (t,x), φ.contDiff.comp (contDiff_const.prodMk contDiff_id),
    hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (φ.tsupport_subset hz).2

theorem spatialTest_dx (φ : D.Test a b) (t : ℝ) (j : Fin d) :
    TestFunction.lineDerivCLM ℝ (axis j) (spatialTest φ t) =
      spatialTest (Domain.dx j φ) t := by
  apply TestFunction.ext
  intro x
  rw [TestFunction.lineDerivCLM_apply_of_le le_top,
    ((spatialTest φ t).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact testField_spatial φ t x j

theorem testDistribution_coord (w : D.Velocity) (ψ : 𝓓(D.region, ℝ)) (i : Fin d) :
    D.toDistribution w ψ i = ∫ x, w x i * ψ x ∂D.bulk := by
  have hi : Integrable (fun x => ψ x • w x) D.bulk :=
    memLp_one_iff_integrable.mp ((D.test_memLp ψ).smul (Lp.memLp w))
  rw [← D.testPairing_apply, D.testPairing_integral]
  change (EuclideanSpace.proj i : Point d →L[ℝ] ℝ) (∫ x, ψ x • w x ∂D.bulk) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm (ψ x) (w x i)

theorem test_gradient_ibp (w : D.VGraph) (φ : D.Test a b) (t : ℝ) (i j : Fin d) :
    (∫ x, w.val.snd j x i * φ (t,x) ∂D.bulk) =
      -(∫ x, D.VEmbed w x i * Domain.dx j φ (t,x) ∂D.bulk) := by
  have h := congrArg (fun T : 𝓓'(D.region, Point d) => T (spatialTest φ t))
    (D.VEmbed_hasGrad w j).symm
  dsimp only at h
  rw [Distribution.lineDerivCLM_apply, spatialTest_dx] at h
  change (∫ x, w.val.snd j x i * spatialTest φ t x ∂D.bulk) =
    -(∫ x, D.VEmbed w x i * spatialTest (Domain.dx j φ) t x ∂D.bulk)
  rw [← testDistribution_coord, ← testDistribution_coord, h]
  rfl

theorem test_lap_integral (w : D.VGraph) (φ : D.Test a b) (t : ℝ) (i : Fin d) :
    (∫ x, D.VEmbed w x i * Domain.lap φ (t,x) ∂D.bulk) =
      ∑ j, ∫ x, D.VEmbed w x i * Domain.dx j (Domain.dx j φ) (t,x) ∂D.bulk := by
  simp only [Domain.lap, sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ =>
    velocity_integrable i (coefficient (Domain.dx j (Domain.dx j φ))) t (D.VEmbed w)

variable (X : Fin d → D.Test a b) (hx : divTest X = 0)

theorem testPath_viscosity (w : D.VGraph) (t : ℝ) :
    ⟪(testPath X hx t).val.snd, w.val.snd⟫ =
      -(∑ i, ∫ x, D.VEmbed w x i * Domain.lap (X i) (t,x) ∂D.bulk) := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp_rw [testPath_grad, testVelocity_inner, test_gradient_ibp, test_lap_integral,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem testPath_convection (hd : d = 2 ∨ d = 3) (w : D.VGraph) (t : ℝ) :
    D.trilinear hd w w (testPath X hx t) =
      -(∑ i, ∑ j, convPair i j (coefficient (Domain.dx j (X i))) t (D.VEmbed w) (D.VEmbed w)) := by
  rw [D.trilinear_skew, D.trilinear_apply, Finset.sum_comm (f := fun i j =>
    convPair i j (coefficient (Domain.dx j (X i))) t (D.VEmbed w) (D.VEmbed w))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [testPath_grad]
  simp only [convPair]
  rw [← integral_finsetSum _ (fun i _ =>
    conv_integrable i j (coefficient (Domain.dx j (X i))) t (D.VEmbed w) (D.VEmbed w))]
  apply integral_congr_ae
  filter_upwards [testVelocity_ae (fun i => Domain.dx j (X i)) t] with x he
  rw [he, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change D.VEmbed w x j * (Domain.dx j (X i) (t,x) * D.VEmbed w x i) =
    D.VEmbed w x i * D.VEmbed w x j * Domain.dx j (X i) (t,x)
  ring

theorem testPath_body {f : Force d} (hf : Continuous f) (t : ℝ) :
    (∫ x, ⟪f (t,x), D.VEmbed (testPath X hx t) x⟫ ∂D.bulk) =
      ∑ i, ∫ x, f (t,x) i * X i (t,x) ∂D.bulk := by
  rw [testPath_value, ← integral_finsetSum _ (fun i _ => body_spatial i hf (X i) t)]
  apply integral_congr_ae
  filter_upwards [testVelocity_ae X t] with x he
  rw [he, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => Real.inner_apply _ _

end
end NavierStokes.Pressure
