module

public import NavierStokes.Potential.Neumann

/-!
# Distributional Laplacian and compactly supported Neumann tests
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

variable {d : ℕ} (D : Domain d)

def testPartial (i : Fin d) : 𝓓(D.region, ℝ) →L[ℝ] 𝓓(D.region, ℝ) :=
  TestFunction.lineDerivCLM ℝ (axis i)

def testLaplace (φ : 𝓓(D.region, ℝ)) : 𝓓(D.region, ℝ) := ∑ i, D.testPartial i (D.testPartial i φ)

def testScalar (φ : 𝓓(D.region, ℝ)) : D.Bulk ℝ := (D.test_memLp φ).toLp _

theorem testScalar_ae (φ : 𝓓(D.region, ℝ)) : ⇑(D.testScalar φ) =ᵐ[D.bulk] φ :=
  (D.test_memLp φ).coeFn_toLp

theorem testScalar_inner (φ : 𝓓(D.region, ℝ)) (u : D.Bulk ℝ) :
    ⟪u,D.testScalar φ⟫ = D.toDistribution u φ := by
  rw [L2.inner_def,← D.testPairing_apply,D.testPairing_integral]
  apply integral_congr_ae
  filter_upwards [D.testScalar_ae φ] with x hx
  simp [hx]

def testScalarJet (φ : 𝓓(D.region, ℝ)) : D.ScalarH1 := by
  let g : D.Derivs ℝ := WithLp.toLp 2 (fun i => D.testScalar (D.testPartial i φ))
  let z : D.Jet ℝ := WithLp.toLp 2 (D.testScalar φ,g)
  have hr : D.Represents z φ := by
    refine ⟨φ.contDiff,D.testScalar_ae φ,fun i => (D.testScalar_ae (D.testPartial i φ)).trans ?_⟩
    exact ae_of_all _ fun x => by
      rw [testPartial,TestFunction.lineDerivCLM_apply_of_le le_top,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact ⟨z,hr.hasGrad⟩

theorem scalar_parts (u : D.ScalarH1) (φ : 𝓓(D.region, ℝ)) :
    ⟪u.val.snd,(D.testScalarJet φ).val.snd⟫ = - D.toDistribution u.val.fst (D.testLaplace φ) := by
  have hg : D.HasGrad u.val.fst u.val.snd := u.property
  rw [PiLp.inner_apply,testLaplace,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪u.val.snd i,D.testScalar (D.testPartial i φ)⟫ = _
  rw [D.testScalar_inner,← hg i,Distribution.lineDerivCLM_apply]
  rfl

theorem testLaplace_mass (φ : 𝓓(D.region, ℝ)) :
    D.scalarMass (D.testScalar (D.testLaplace φ)) = 0 := by
  have h := D.scalar_parts D.constantJet φ
  rw [← D.testScalar_inner] at h
  change ⟪(0 : D.Derivs ℝ),_⟫ = -D.scalarMass (D.testScalar (D.testLaplace φ)) at h
  rw [inner_zero_left,eq_neg_iff_add_eq_zero,zero_add] at h
  exact h

variable [NeZero d]

theorem neumann_distribution (f : D.Bulk ℝ) (φ : 𝓓(D.region, ℝ)) :
    D.toDistribution (D.neumann f).val.fst (D.testLaplace φ) =
      D.toDistribution (D.centered f) φ := by
  have h := D.neumann_weak f (D.testScalarJet φ)
  rw [D.scalar_parts,neg_inj] at h
  exact h.trans (D.testScalar_inner φ _)

theorem neumann_testLaplace (φ : 𝓓(D.region, ℝ)) :
    D.neumann (D.testScalar (D.testLaplace φ)) =
      D.testScalarJet φ - (D.scalarMass (D.testScalar φ) / volume.real D.carrier) • D.constantJet := by
  symm
  apply D.neumann_unique
  · change D.scalarMass (D.testScalar φ -
      (D.scalarMass (D.testScalar φ) / volume.real D.carrier) • D.scalarOne) = 0
    rw [← D.centered_apply, D.centered_mass]
  intro v
  rw [D.centered_eq (D.testLaplace_mass φ)]
  change ⟪(D.testScalarJet φ).val.snd -
    (D.scalarMass (D.testScalar φ) / volume.real D.carrier) • (0 : D.Derivs ℝ),v.val.snd⟫ = _
  rw [smul_zero,sub_zero,real_inner_comm,D.scalar_parts,← D.testScalar_inner,real_inner_comm]

end
end NavierStokes.Domain
