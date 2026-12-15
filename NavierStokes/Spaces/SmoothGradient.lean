module

public import NavierStokes.Spaces.Density
public import NavierStokes.Spaces.ClosedGraph
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Agreement of smooth and weak gradients

Testing with compactly supported functions eliminates all boundary
terms even if the smooth field itself does not vanish on the wall.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Distributions

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

theorem distribution_ae_integral {u : D.Bulk E} {f : Point d → E} (hu : ⇑u =ᵐ[D.bulk] f)
    (φ : 𝓓(D.region, ℝ)) : D.toDistribution u φ = ∫ x, φ x • f x := by
  rw [← D.testPairing_apply,D.testPairing_integral]
  have he : (∫ x, φ x • u x ∂D.bulk) = ∫ x in D.carrier, φ x • f x := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [show φ x = 0 from φ.zero_on_compl hx,zero_smul]

theorem Represents.hasGrad {z : D.Jet E} {f : Point d → E} (hf : D.Represents z f) :
    D.HasGrad z.fst z.snd := by
  intro i
  ext φ
  rw [Distribution.lineDerivCLM_apply,distribution_ae_integral hf.2.1,
    distribution_ae_integral (hf.2.2 i)]
  have hd : ⇑(TestFunction.lineDerivCLM ℝ (axis i) φ : 𝓓(D.region, ℝ)) =
      fun x => fderiv ℝ φ x (axis i) := by
    funext x
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [hd]
  symm
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hf.1.continuous).integrable_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ _).smul_right
  · exact (φ.continuous.smul ((hf.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  · exact (φ.continuous.smul hf.1.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  · exact fun x _ => φ.contDiff.differentiable (by simp) x
  · exact fun x _ => hf.1.differentiable (by simp) x

theorem closure_smoothJets [NeZero d] (D : Domain d) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    closure (D.smoothJets E : Set (D.Jet E)) = (D.gradientGraph E : Set (D.Jet E)) := by
  apply Subset.antisymm
  · apply closure_minimal _ (D.gradientGraph_isClosed E)
    rintro z ⟨f,hf,_⟩
    exact hf.hasGrad
  · intro z hz
    exact HasGrad.smooth_density (show D.HasGrad z.fst z.snd from hz)

end NavierStokes.Domain
