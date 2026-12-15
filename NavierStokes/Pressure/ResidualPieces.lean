module

public import NavierStokes.Pressure.ConvectionLinear

/-!
# The four terms of a scalar momentum test

We separate the time derivative, Laplacian, convection and force. For
continuous forcing the inner integral is well defined at every time,
including times outside the interval of integration.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open MeasureTheory Set
open scoped Distributions BoundedContinuousFunction

variable {d : ℕ} {D : Domain d} {a b : ℝ} {u : D.Path} {f : Force d}

theorem body_integrable (D : Domain d) (a b : ℝ) (hf : Continuous f) :
    Integrable f ((timeMeasure a b).prod D.bulk) := by
  rw [timeMeasure, Domain.bulk, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod D.compact_closure)).mono_set
    (prod_mono Ioo_subset_Icc_self subset_closure)

def coefficient : D.Test a b →L[ℝ] (SpaceTime d →ᵇ ℝ) :=
  TestFunction.toBoundedContinuousFunctionCLM ℝ

theorem coefficient_apply (φ : D.Test a b) (z : SpaceTime d) : coefficient φ z = φ z := rfl

variable (i : Fin d)

theorem body_spatial (hf : Continuous f) (φ : D.Test a b) (t : ℝ) :
    Integrable (fun x => f (t,x) i * φ (t,x)) D.bulk := by
  have h : Continuous (fun z => f z i * φ z) :=
    ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp hf).mul φ.continuous
  exact ((h.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    D.compact_closure).mono_set subset_closure

theorem body_time (hf : Continuous f) (φ : D.Test a b) :
    Integrable (fun t => ∫ x, f (t,x) i * φ (t,x) ∂D.bulk) (timeMeasure a b) :=
  (force_integrable i (coefficient φ) (body_integrable D a b hf)).integral_prod_left

theorem conv_sum_spatial (u : D.Path) (φ : D.Test a b) (t : ℝ) :
    Integrable (fun x => ∑ j, u t x i * u t x j * Domain.dx j φ (t,x)) D.bulk :=
  integrable_finsetSum _ fun j _ => conv_integrable i j (coefficient (Domain.dx j φ)) t (u t) (u t)

theorem conv_sum_time (hu : MemLp u 2 (timeMeasure a b)) (φ : D.Test a b) :
    Integrable (fun t => ∑ j, convPair i j (coefficient (Domain.dx j φ)) t (u t) (u t))
      (timeMeasure a b) :=
  integrable_finsetSum _ fun j _ => convPair_integrable i j (coefficient (Domain.dx j φ)) hu hu

theorem tested_integrable (u : D.Path) (hf : Continuous f) (φ : D.Test a b) (t : ℝ) :
    Integrable (Domain.tested u f i φ t) D.bulk := by
  change Integrable (fun x => Domain.tested u f i φ t x) D.bulk
  simp only [Domain.tested, neg_mul]
  exact (((velocity_integrable i (coefficient (Domain.dt φ)) t (u t)).neg.sub
    (conv_sum_spatial i u φ t)).sub
      (velocity_integrable i (coefficient (Domain.lap φ)) t (u t))).sub (body_spatial i hf φ t)

theorem tested_slice (u : D.Path) (hf : Continuous f) (φ : D.Test a b) (t : ℝ) :
    (∫ x, Domain.tested u f i φ t x ∂D.bulk) =
      -(∫ x, u t x i * coefficient (Domain.dt φ) (t,x) ∂D.bulk)
      - (∑ j, convPair i j (coefficient (Domain.dx j φ)) t (u t) (u t))
      - (∫ x, u t x i * coefficient (Domain.lap φ) (t,x) ∂D.bulk)
      - (∫ x, f (t,x) i * φ (t,x) ∂D.bulk) := by
  have h₁ := (velocity_integrable i (coefficient (Domain.dt φ)) t (u t)).neg
  have h₂ := velocity_integrable i (coefficient (Domain.lap φ)) t (u t)
  have h₃ := conv_sum_spatial i u φ t
  have h₄ := body_spatial i hf φ t
  simp only [Domain.tested, neg_mul]
  simp only [coefficient_apply] at h₁ h₂ ⊢
  have ha := integral_sub ((h₁.sub h₃).sub h₂) h₄
  have hb := integral_sub (h₁.sub h₃) h₂
  have hc' := integral_sub h₁ h₃
  simp only [Pi.sub_apply, Pi.neg_apply, integral_neg] at ha hb hc'
  rw [ha, hb, hc']
  have hc (j) : Integrable (fun x => u t x i * u t x j * Domain.dx j φ (t,x)) D.bulk :=
    conv_integrable i j (coefficient (Domain.dx j φ)) t (u t) (u t)
  rw [integral_finsetSum _ (fun j _ => hc j)]
  rfl

theorem tested_time (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f) (φ : D.Test a b) :
    Integrable (fun t => ∫ x, Domain.tested u f i φ t x ∂D.bulk) (timeMeasure a b) := by
  simp only [tested_slice i u hf]
  exact (((velocity_time i (coefficient (Domain.dt φ)) hu).neg.sub
    (conv_sum_time i hu φ)).sub
      (velocity_time i (coefficient (Domain.lap φ)) hu)).sub (body_time i hf φ)

end
end NavierStokes.Pressure
