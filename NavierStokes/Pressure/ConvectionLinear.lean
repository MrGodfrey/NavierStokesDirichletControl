module

public import NavierStokes.Pressure.ConvectionTime

/-!
# The linear velocity and forcing terms

A constant coordinate vector in L² supplies the second entry of the
bilinear velocity pairing. The forcing is a function on spacetime, so its
pairing is computed by the product measure and Fubini.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction

variable {d : ℕ} {D : Domain d} (i : Fin d) (B : SpaceTime d →ᵇ ℝ)

theorem axis_pair_ae (t : ℝ) (v : D.Velocity) :
    (fun x => v x i * (Lp.const 2 D.bulk (axis i)) x i * B (t,x)) =ᵐ[D.bulk]
      (fun x => v x i * B (t,x)) := by
  filter_upwards [Lp.coeFn_const 2 D.bulk (axis i)] with x hx
  rw [hx]
  simp [axis]

theorem velocity_integrable (t : ℝ) (v : D.Velocity) :
    Integrable (fun x => v x i * B (t,x)) D.bulk :=
  (conv_integrable i i B t v (Lp.const 2 D.bulk (axis i))).congr (axis_pair_ae i B t v)

theorem axis_pair_eq (t : ℝ) (v : D.Velocity) :
    convPair i i B t v (Lp.const 2 D.bulk (axis i)) = ∫ x, v x i * B (t,x) ∂D.bulk :=
  integral_congr_ae (axis_pair_ae i B t v)

section Time

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {u : D.Path}

theorem velocity_time (hu : MemLp u 2 μ) :
    Integrable (fun t => ∫ x, u t x i * B (t,x) ∂D.bulk) μ := by
  have h := convPair_integrable i i B hu (memLp_const (Lp.const 2 D.bulk (axis i)))
  simp only [axis_pair_eq] at h
  exact h

def velocityCLM (hu : MemLp u 2 μ) : (SpaceTime d →ᵇ ℝ) →L[ℝ] ℝ :=
  convCLM i i hu (memLp_const (Lp.const 2 D.bulk (axis i)))

theorem velocityCLM_apply (hu : MemLp u 2 μ) :
    velocityCLM i hu B = ∫ t, ∫ x, u t x i * B (t,x) ∂D.bulk ∂μ := by
  change (∫ t, convPair i i B t (u t) (Lp.const 2 D.bulk (axis i)) ∂μ) = _
  simp only [axis_pair_eq]

end Time

variable {μ : Measure ℝ} {f : Force d}

theorem force_integrable (hf : Integrable f (μ.prod D.bulk)) :
    Integrable (fun z => f z i * B z) (μ.prod D.bulk) := by
  apply (hf.norm.mul_const ‖B‖).mono'
  · exact ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable).mul B.continuous.aestronglyMeasurable
  · exact ae_of_all _ fun z => (norm_mul _ _).le.trans
      (mul_le_mul (PiLp.norm_apply_le (f z) i) (B.norm_coe_le_norm z)
        (norm_nonneg _) (norm_nonneg _))

theorem force_integral_bound (hf : Integrable f (μ.prod D.bulk)) :
    ‖∫ z, f z i * B z ∂μ.prod D.bulk‖ ≤ (∫ z, ‖f z‖ ∂μ.prod D.bulk) * ‖B‖ := by
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (force_integrable i B hf).norm (hf.norm.mul_const _) fun z => (norm_mul _ _).le.trans
      (mul_le_mul (PiLp.norm_apply_le (f z) i) (B.norm_coe_le_norm z)
        (norm_nonneg _) (norm_nonneg _)))

def forceCLM (hf : Integrable f (μ.prod D.bulk)) : (SpaceTime d →ᵇ ℝ) →L[ℝ] ℝ :=
  let T : (SpaceTime d →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun B => ∫ z, f z i * B z ∂μ.prod D.bulk
      map_add' := fun B C => by
        simp only [add_apply, mul_add]
        exact integral_add (force_integrable i B hf) (force_integrable i C hf)
      map_smul' := fun a B => by
        simp only [smul_apply, mul_smul_comm, integral_smul, RingHom.id_apply] }
  T.mkContinuous (∫ z, ‖f z‖ ∂μ.prod D.bulk) (fun B => force_integral_bound i B hf)

theorem forceCLM_apply [SFinite μ] (hf : Integrable f (μ.prod D.bulk)) :
    forceCLM i hf B = ∫ t, ∫ x, f (t,x) i * B (t,x) ∂D.bulk ∂μ :=
  integral_prod _ (force_integrable i B hf)

end
end NavierStokes.Pressure
