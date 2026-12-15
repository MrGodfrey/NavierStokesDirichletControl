module

public import NavierStokes.Potential.Pullback
public import NavierStokes.Potential.WallMotion

/-!
# Jacobians and chain-rule coefficients of a smooth deformation
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter NavierStokes.Potential
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {D : Domain d}

theorem smooth_det :
    ContDiff ℝ ∞ (fun A : Point d →L[ℝ] Point d => A.det) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hdet (A : Point d →L[ℝ] Point d) :
      A.det = ∑ σ : Equiv.Perm (Fin d), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        ∏ i, A (axis i) (σ i) := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp [LinearMap.toMatrix_apply,b,axis]
  simp_rw [hdet]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  suffices ∀ s : Finset (Fin d), ContDiff ℝ ∞ (fun A : Point d →L[ℝ] Point d =>
      ∏ i ∈ s, A (axis i) (σ i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (σ i)).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)).mul ih

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The parameter space may be a finite product of motion parameters. -/
structure Motion (D : Domain d) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  phi : P → Point d → Point d
  smooth : ContDiff ℝ ∞ phi.uncurry
  zero : ∀ y, phi 0 y = y
  regular : ∀ᶠ p in 𝓝 (0 : P), Function.Bijective (phi p) ∧
    ContDiff ℝ ∞ (Function.invFun (phi p)) ∧ (∀ y, 0 < (fderiv ℝ (phi p) y).det) ∧
    Set.BijOn (phi p) D.carrier D.carrier

def WallMotion.motion (M : D.WallMotion) : D.Motion (Point d) :=
  ⟨M.phi,M.smooth,M.zero,M.regular⟩

namespace Motion

variable (M : D.Motion P)

def J (p : P) (x : Point d) := (fderiv ℝ (M.phi p) x).det

def entry (i j : Fin d) (p : P) (x : Point d) := fderiv ℝ (M.phi p) x (axis i) j

theorem smooth_dx :
    ContDiff ℝ ∞ (fun q : P × Point d => fderiv ℝ (M.phi q.1) q.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun x p => M.phi p x)) :=
    M.smooth.comp (contDiff_snd.prodMk contDiff_fst)
  exact (Pressure.param_deriv_smooth h).comp (contDiff_snd.prodMk contDiff_fst)

theorem smooth_J : ContDiff ℝ ∞ M.J.uncurry := smooth_det.comp M.smooth_dx

theorem smooth_entry (i j : Fin d) : ContDiff ℝ ∞ (M.entry i j).uncurry :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (M.smooth_dx.clm_apply contDiff_const)

theorem J_zero (x : Point d) : M.J 0 x = 1 := by
  rw [J,show M.phi 0 = id from funext M.zero,fderiv_id]
  exact LinearMap.det_id

theorem entry_zero (i j : Fin d) (x : Point d) : M.entry i j 0 x = if i = j then 1 else 0 := by
  rw [entry,show M.phi 0 = id from funext M.zero,fderiv_id]
  simp [axis,eq_comm]

theorem eventually_reparam : ∀ᶠ p in 𝓝 (0 : P),
    ∃ A : D.Reparam, A.f = M.phi p ∧ ∀ x, 0 < M.J p x := by
  filter_upwards [M.regular] with p hp
  obtain ⟨hb,hi,hj,hd⟩ := hp
  exact ⟨⟨M.phi p,Function.invFun (M.phi p),M.smooth.comp (contDiff_const.prodMk contDiff_id),
    hi,Function.leftInverse_invFun hb.1,Function.rightInverse_invFun hb.2,hd⟩,rfl,hj⟩

def weight (p : P) : D.Bulk ℝ →L[ℝ] D.Bulk ℝ := D.mulFamily M.smooth_J p

theorem smooth_weight : ContDiff ℝ ∞ M.weight := D.mulFamily_smooth M.smooth_J

theorem weight_zero : M.weight 0 = ContinuousLinearMap.id ℝ _ := by
  ext u : 1
  apply Lp.ext
  refine (D.mulFamily_ae M.smooth_J 0 u).trans ?_
  exact ae_of_all _ fun x => by simp [J_zero]

variable {M} {p : P} (A : D.Reparam)

theorem integral_change (ha : A.f = M.phi p) (hj : ∀ x, 0 < M.J p x)
    (g : Point d → ℝ) : (∫ x, g x ∂D.bulk) = ∫ x, M.J p x * g (A.f x) ∂D.bulk := by
  have hd (x) (_ : x ∈ D.carrier) := (A.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    (s := D.carrier)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume D.isOpen.measurableSet
    hd A.bij.injOn g
  rw [A.bij.image_eq] at he
  refine he.trans ?_
  exact integral_congr_ae (ae_of_all _ fun x => by
    change |(fderiv ℝ A.f x).det| * g (A.f x) = M.J p x * g (A.f x)
    rw [ha]
    exact congrArg (· * g (M.phi p x)) (abs_of_pos (hj x)))

theorem inner_change (ha : A.f = M.phi p) (hj : ∀ x, 0 < M.J p x)
    (u v : D.Bulk ℝ) : ⟪u,v⟫ = ⟪M.weight p (A.pull u),A.pull v⟫ := by
  rw [L2.inner_def,L2.inner_def,integral_change A ha hj]
  apply integral_congr_ae
  filter_upwards [D.mulFamily_ae M.smooth_J p (A.pull u),A.pull_ae u,A.pull_ae v]
    with x hx hu hv
  rw [weight,hx,hu,hv,Real.inner_apply,Real.inner_apply]
  simp [mul_assoc]

end Motion
end
end NavierStokes.Domain
