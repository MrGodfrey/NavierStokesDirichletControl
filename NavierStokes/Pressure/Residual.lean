module

public import NavierStokes.Pressure.ResidualPieces
public import NavierStokes.Pressure.TestInverse

/-!
# The scalar residual continuous linear functional

All integrations in Domain.tested are defined. The continuous functional
agrees with the iterated integral in Domain.Momentum on every scalar test.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open MeasureTheory
open scoped Distributions BoundedContinuousFunction

variable {d : ℕ} {D : Domain d} {a b : ℝ} {u : D.Path} {f : Force d}

def dtCLM : D.Test a b →L[ℝ] D.Test a b :=
  TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : Point d))

def lapCLM : D.Test a b →L[ℝ] D.Test a b :=
  ∑ i : Fin d, dx i ∘L dx i

theorem lapCLM_apply (φ : D.Test a b) : lapCLM φ = Domain.lap φ := by
  rw [lapCLM, sum_apply]
  rfl

variable (i : Fin d) (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)

def residual (i : Fin d) (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f) :
    D.Test a b →L[ℝ] ℝ :=
  -(velocityCLM i hu ∘L coefficient ∘L dtCLM)
    - (∑ j, convCLM i j hu hu ∘L coefficient ∘L dx j)
    - (velocityCLM i hu ∘L coefficient ∘L lapCLM)
    - (forceCLM i (body_integrable D a b hf) ∘L coefficient)

include hf hu

theorem residual_apply (φ : D.Test a b) :
    residual i hu hf φ =
      ∫ t, ∫ x, Domain.tested u f i φ t x ∂D.bulk ∂timeMeasure a b := by
  have h₁ := (velocity_time i (coefficient (Domain.dt φ)) hu).neg
  have h₂ := velocity_time i (coefficient (Domain.lap φ)) hu
  have h₃ := conv_sum_time i hu φ
  have h₄ := body_time i hf φ
  have ha := integral_sub ((h₁.sub h₃).sub h₂) h₄
  have hb := integral_sub (h₁.sub h₃) h₂
  have hc := integral_sub h₁ h₃
  simp only [Pi.sub_apply, Pi.neg_apply, integral_neg] at ha hb hc
  simp only [tested_slice i u hf]
  rw [ha, hb, hc, integral_finsetSum _ (fun j _ =>
    convPair_integrable i j (coefficient (Domain.dx j φ)) hu hu)]
  simp only [residual, sub_apply, neg_apply,
    sum_apply, ContinuousLinearMap.comp_apply, lapCLM_apply,
    velocityCLM_apply, forceCLM_apply]
  rfl

theorem momentum_iff (p : D.Pressure a b) :
    Domain.Momentum u f p ↔ ∀ i : Fin d, ∀ φ, residual i hu hf φ = p (Domain.dx i φ) := by
  constructor
  · intro h i φ
    rw [residual_apply]
    exact (h i φ).2.2
  · intro h i φ
    exact ⟨ae_of_all _ (tested_integrable i u hf φ), tested_time i hu hf φ,
      (residual_apply i hu hf φ).symm.trans (h i φ)⟩

end
end NavierStokes.Pressure
