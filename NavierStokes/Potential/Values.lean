module

public import NavierStokes.Potential.TransportSolution
public import NavierStokes.Spaces.HighTangent

/-!
# Differentiating a smooth scalar family as an L²-valued map
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter NavierStokes.Potential
open scoped ContDiff Topology RealInnerProductSpace Distributions

variable {d : ℕ} (D : Domain d) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

attribute [local instance] compactCarrier

def values : C(closure D.carrier,ℝ) →L[ℝ] D.Bulk ℝ :=
  (ContinuousLinearMap.apply ℝ (D.Bulk ℝ) D.scalarOne) ∘L D.coefficient

theorem values_ae (F : C(closure D.carrier,ℝ)) :
    ⇑(D.values F) =ᵐ[D.bulk] D.coefficientExt F := by
  refine (D.coefficient_ae F D.scalarOne).trans ?_
  filter_upwards [D.scalarOne_ae] with x hx
  simp [hx]

variable {f : P → Point d → ℝ}

def family (hf : ContDiff ℝ ∞ f.uncurry) (p : P) :=
  D.values (slice (closure D.carrier) hf p)

theorem family_smooth (hf : ContDiff ℝ ∞ f.uncurry) : ContDiff ℝ ∞ (D.family hf) :=
  D.values.contDiff.comp (slice_smooth hf)

theorem family_ae (hf : ContDiff ℝ ∞ f.uncurry) (p : P) :
    ⇑(D.family hf p) =ᵐ[D.bulk] f p := by
  refine (D.values_ae _).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.coefficientExt_eq _ hx]
  rfl

theorem family_deriv (hf : ContDiff ℝ ∞ f.uncurry) (p v : P) :
    ⇑(fderiv ℝ (D.family hf) p v) =ᵐ[D.bulk] fun x => fderiv ℝ (fun q => f q x) p v := by
  have h := D.values.hasFDerivAt.comp p (slice_derivative (K := closure D.carrier) hf p)
  change ⇑(fderiv ℝ (D.values ∘ slice (closure D.carrier) hf) p v) =ᵐ[D.bulk] _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  refine (D.values_ae _).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.coefficientExt_eq _ hx]
  rfl

theorem scalarTest_ext {u v : D.Bulk ℝ}
    (h : ∀ φ : 𝓓(D.region, ℝ), ⟪u,D.testScalar φ⟫ = ⟪v,D.testScalar φ⟫) : u = v := by
  apply D.toDistribution_injective
  ext φ
  rw [← testScalar_inner,← testScalar_inner,h]

theorem scalarFunctional_ext {F G : StrongDual ℝ (D.Bulk ℝ)}
    (h : ∀ φ : 𝓓(D.region, ℝ), F (D.testScalar φ) = G (D.testScalar φ)) : F = G := by
  apply (InnerProductSpace.toDual ℝ (D.Bulk ℝ)).symm.injective
  apply D.scalarTest_ext
  simpa only [InnerProductSpace.toDual_symm_apply] using h

variable {D}

namespace Motion

variable (M : D.Motion P)

def velocity (v : P) (x : Point d) : Point d := fderiv ℝ (fun p => M.phi p x) 0 v

theorem velocity_smooth (v : P) : ContDiff ℝ ∞ (M.velocity v) :=
  ((Pressure.param_deriv_smooth M.smooth).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

def along (v : P) : D.ScalarH1 →L[ℝ] D.Bulk ℝ :=
  ∑ i, D.mulFamily (f := fun (_ : ℝ) x => M.velocity v x i)
    ((contDiff_euclidean.mp (M.velocity_smooth v) i).comp contDiff_snd) 0 ∘L
      D.projD i ∘L D.scalarDeriv

theorem along_ae (v : P) (u : D.ScalarH1) :
    D.HasXderiv (M.velocity v) u (M.along v u) := by
  unfold HasXderiv along
  rw [sum_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hi (i : Fin d) := D.mulFamily_ae (f := fun (_ : ℝ) x => M.velocity v x i)
    ((contDiff_euclidean.mp (M.velocity_smooth v) i).comp contDiff_snd) 0 (u.val.snd i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem smooth_value {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (fun p x => g (M.phi p x))) := hg.comp M.smooth

theorem along_deriv {u : D.ScalarH1} {g : Point d → ℝ} (hg : D.Represents u.val g) (v : P) :
    fderiv ℝ (D.family (M.smooth_value hg.1)) 0 v = M.along v u := by
  apply Lp.ext
  refine (D.family_deriv _ _ _).trans (EventuallyEq.trans ?_ (M.along_ae v u).symm)
  filter_upwards [ae_all_iff.mpr hg.2.2] with x hx
  have h : ContDiff ℝ ∞ (fun p => M.phi p x) := M.smooth.comp (contDiff_id.prodMk contDiff_const)
  change fderiv ℝ (g ∘ fun p => M.phi p x) 0 v = _
  rw [fderiv_comp _ (hg.1.differentiable (by simp) _) (h.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,M.zero]
  change fderiv ℝ g x (M.velocity v x) = _
  conv_lhs => rw [← sum_axis (M.velocity v x),map_sum]
  simp only [hx,map_smul,smul_eq_mul]

end Motion
end
end NavierStokes.Domain
