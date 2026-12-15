module

public import NavierStokes.Stress.WallHarmonic

/-!
# The actual area weight on a vertical graph

Use the Gram determinant as the smooth weight in the adjoint construction.
There is no need to divide by a component of the normal.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Stress.External.WallPatch

open HarmonicJet NavierStokes.Potential

variable {D : Domain 3} (P : WallPatch D)
    (hP : ContDiffOn ℝ ∞ P.param P.U)

include hP

theorem jac_smooth : ContDiffOn ℝ ∞ (Area.jac P.param) P.U := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := fun (i : Fin 2) x => fderiv ℝ P.param x (e i)
  have ha (i) : ContDiffOn ℝ ∞ (a i) P.U :=
    (hP.fderiv_of_isOpen P.ho (by simp)).clm_apply contDiffOn_const
  have he (x) : Area.jac P.param x ^ 2 =
      ⟪a 0 x,a 0 x⟫ * ⟪a 1 x,a 1 x⟫ - ⟪a 0 x,a 1 x⟫ * ⟪a 1 x,a 0 x⟫ := by
    have h := (fderiv ℝ P.param x).toLinearMap.normDet_sq_eq_det_gram e
    rw [Matrix.det_fin_two] at h
    simp only [Matrix.gram_apply] at h
    exact h
  have hsq : ContDiffOn ℝ ∞ (fun x => Area.jac P.param x ^ 2) P.U := by
    simp_rw [he]
    exact (((ha 0).inner ℝ (ha 0)).mul ((ha 1).inner ℝ (ha 1))).sub
      (((ha 0).inner ℝ (ha 1)).mul ((ha 1).inner ℝ (ha 0)))
  have hn (x) (hx : x ∈ P.U) : Area.jac P.param x ≠ 0 := by
    intro hz
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz)
      (LinearMap.ker_eq_bot.mpr (P.param_deriv_inj hP x hx))
  refine (hsq.sqrt (fun x hx => pow_ne_zero 2 (hn x hx))).congr (fun x _ => ?_)
  exact (Real.sqrt_sq (fderiv ℝ P.param x).toLinearMap.normDet_nonneg).symm

theorem local_pairing {V : Set (Point 3)} (ho : IsOpen V) (hm : MapsTo P.param P.U V)
    {f g : Point 3 → ℝ} {ψ : Scalar} (hs : tsupport ψ ⊆ P.U)
    (hf : ∀ x ∈ P.U, f (P.param x) = ψ x)
    (hoff : ∀ y : Boundary D, y ∉ P.graph '' P.U → f y.val = 0)
    (hg : ContDiff ℝ ∞ g)
    (hz : ∀ x ∈ D.carrier ∩ V, NavierStokes.Potential.lap g x = 0 ∧ dir (axis 2) g x = 0) :
    (∫ y, f y * fderiv ℝ g y (D.normal y) ∂D.surface) =
      (Area.surfaceScale 3 : ℝ) * ∫ x, Area.jac P.param x * ψ x *
        normalTrace (P.component 0) (P.component 1) (g ∘ P.param) x := by
  have hzero : ∀ᵐ y ∂D.surface, y ∉ P.param '' P.U → f y * fderiv ℝ g y (D.normal y) = 0 := by
    filter_upwards [D.ae_boundary] with y hy
    intro hn
    have he : (⟨y,hy⟩ : Boundary D) ∉ P.graph '' P.U := by
      rintro ⟨x,hx,h⟩
      exact hn ⟨x,hx,congrArg Subtype.val h⟩
    exact mul_eq_zero_of_left (hoff ⟨y,hy⟩ he) _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero,
    Area.integral_surface D (by simp [Plane,Point]) P.ho hP P.param_inj (P.param_deriv_inj hP)
      (fun x _ => (P.graph x).property),smul_eq_mul]
  congr 1
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.U) ?_)
  · apply setIntegral_congr_fun P.ho.measurableSet
    intro x hx
    dsimp only
    rw [hf x hx,(P.graph_harmonic hP ho hm hg hz).2 x hx,smul_eq_mul,mul_assoc]
    rfl
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => hx (hs h)),mul_zero,zero_mul]

end NavierStokes.Stress.External.WallPatch
