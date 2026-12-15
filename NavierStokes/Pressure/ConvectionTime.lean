module

public import NavierStokes.Pressure.Convection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time integrability of the convective pairing

The scalar spatial integral depends jointly continuously on time and
two L² classes. Composing with the measurable paths requires no joint
choice of representatives. The double integral gives a continuous linear
functional on bounded continuous spacetime coefficients.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction Topology

variable {d : ℕ} {D : Domain d} (i j : Fin d) (B : SpaceTime d →ᵇ ℝ)

theorem convPair_continuous (D : Domain d) :
    Continuous (fun z : ℝ × D.Velocity × D.Velocity => convPair i j B z.1 z.2.1 z.2.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let C := fun p : ℝ × D.Velocity × D.Velocity =>
    ‖p.2.1-z.2.1‖ * ‖p.2.2‖ * ‖B‖ + ‖z.2.1‖ * ‖p.2.2-z.2.2‖ * ‖B‖
  have hx : Continuous (fun p : ℝ × D.Velocity × D.Velocity => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hy : Continuous (fun p : ℝ × D.Velocity × D.Velocity => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hc : Continuous C :=
    (((hx.sub continuous_const).norm.mul hy.norm).mul continuous_const).add
      ((continuous_const.mul (hy.sub continuous_const).norm).mul continuous_const)
  have hc' : Tendsto C (𝓝 z) (𝓝 0) := by
    have h : C z = 0 := by simp [C]
    rw [← h]
    exact hc.tendsto z
  have h := squeeze_zero_norm
    (fun p : ℝ × D.Velocity × D.Velocity => convPair_lipschitz i j B p.1 p.2.1 p.2.2 z.2.1 z.2.2) hc'
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using!
    h.add (((convPair_time i j B z.2.1 z.2.2).comp continuous_fst).tendsto z)

variable {μ : Measure ℝ} {u v : D.Path}

theorem convPair_measurable (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t => convPair i j B t (u t) (v t)) μ :=
  (convPair_continuous i j B D).comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (hu.prodMk hv))

theorem convPair_integrable (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun t => convPair i j B t (u t) (v t)) μ :=
  ((hu.norm.integrable_mul hv.norm).mul_const ‖B‖).mono'
    (convPair_measurable i j B hu.aestronglyMeasurable hv.aestronglyMeasurable)
    (ae_of_all _ (fun t => convPair_bound i j B t (u t) (v t)))

theorem conv_integral_bound (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖∫ t, convPair i j B t (u t) (v t) ∂μ‖ ≤ (∫ t, ‖u t‖ * ‖v t‖ ∂μ) * ‖B‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  exact integral_mono (convPair_integrable i j B hu hv).norm
    ((hu.norm.integrable_mul hv.norm).mul_const ‖B‖)
    (fun t => convPair_bound i j B t (u t) (v t))

theorem convPair_add (C : SpaceTime d →ᵇ ℝ) (t : ℝ) (x y : D.Velocity) :
    convPair i j (B+C) t x y = convPair i j B t x y + convPair i j C t x y := by
  unfold convPair
  rw [← integral_add (conv_integrable i j B t x y) (conv_integrable i j C t x y)]
  simp only [add_apply, mul_add]

theorem convPair_smul (a : ℝ) (t : ℝ) (x y : D.Velocity) :
    convPair i j (a • B) t x y = a • convPair i j B t x y := by
  unfold convPair
  rw [← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by
    simp only [smul_apply, smul_eq_mul]
    ring

def convCLM (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : (SpaceTime d →ᵇ ℝ) →L[ℝ] ℝ :=
  let T : (SpaceTime d →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun B => ∫ t, convPair i j B t (u t) (v t) ∂μ
      map_add' := fun B C => by
        simp only [convPair_add]
        exact integral_add (convPair_integrable i j B hu hv) (convPair_integrable i j C hu hv)
      map_smul' := fun a B => by
        simp only [convPair_smul, RingHom.id_apply]
        exact integral_smul _ _ }
  T.mkContinuous (∫ t, ‖u t‖ * ‖v t‖ ∂μ) (fun B => conv_integral_bound i j B hu hv)

theorem convCLM_apply (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    convCLM i j hu hv B =
      ∫ t, ∫ x, u t x i * v t x j * B (t,x) ∂D.bulk ∂μ := rfl

theorem convCLM_norm (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖convCLM i j hu hv‖ ≤ ∫ t, ‖u t‖ * ‖v t‖ ∂μ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _ => by positivity))
    (fun B => conv_integral_bound i j B hu hv)

theorem convCLM_energy (hu : MemLp u 2 μ) :
    ‖convCLM i j hu hu‖ ≤ ∫ t, ‖u t‖ ^ 2 ∂μ := by
  simp only [pow_two]
  exact convCLM_norm i j hu hu

end
end NavierStokes.Pressure
