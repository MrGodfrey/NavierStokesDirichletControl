module

public import NavierStokes.Potential.Jacobian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Jacobi's determinant formula for real Euclidean endomorphisms -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology Polynomial

namespace NavierStokes.Domain.Piola

variable {d : ℕ}

abbrev End (d : ℕ) := Point d →L[ℝ] Point d

def tr : End d →ₗ[ℝ] ℝ where
  toFun A := LinearMap.trace ℝ (Point d) A.toLinearMap
  map_add' _ _ := map_add (LinearMap.trace ℝ (Point d)) _ _
  map_smul' _ _ := map_smul (LinearMap.trace ℝ (Point d)) _ _

theorem tr_eq_sum (A : End d) : tr A = ∑ i, A (axis i) i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  change LinearMap.trace ℝ (Point d) A.toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  simp [b,LinearMap.toMatrix_apply,axis]

theorem tr_comp (A B : End d) : tr (A ∘L B) = tr (B ∘L A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem tr_smulRight (a : Point d →L[ℝ] ℝ) (v : Point d) :
    tr (a.smulRight v) = a v :=
  LinearMap.trace_smulRight a.toLinearMap v

theorem det_comp (A B : End d) : (A ∘L B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem det_id : (ContinuousLinearMap.id ℝ (Point d)).det = 1 :=
  LinearMap.det_id

theorem det_deriv_identity (B : End d) :
    HasDerivAt (fun t : ℝ => (ContinuousLinearMap.id ℝ (Point d) + t • B).det) (tr B) 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b B.toLinearMap
  let p : ℝ[X] := (1 + (Polynomial.X : ℝ[X]) • M.map (Polynomial.C : ℝ →+* ℝ[X])).det.divX.divX
  have he (t : ℝ) : (ContinuousLinearMap.id ℝ (Point d) + t • B).det =
      1 + tr B * t + p.eval t * t ^ 2 := by
    change LinearMap.det (1 + t • B.toLinearMap) =
      1 + LinearMap.trace ℝ (Point d) B.toLinearMap * t + _
    rw [← LinearMap.det_toMatrix b,map_add,map_smul,LinearMap.toMatrix_one,
      LinearMap.trace_eq_matrix_trace ℝ b]
    exact Matrix.det_one_add_smul t M
  simp_rw [he]
  have hi := hasDerivAt_id' (0:ℝ)
  have h := ((hasDerivAt_const (0:ℝ) 1).add (hi.const_mul (tr B))).add
    ((p.hasDerivAt 0).mul (hi.pow 2))
  simp at h
  exact h

theorem det_deriv (A B K : End d)
    (h : A ∘L K = ContinuousLinearMap.id ℝ _) :
    HasDerivAt (fun t : ℝ => (A + t • B).det) (A.det * tr (K ∘L B)) 0 := by
  have he (t : ℝ) : A + t • B = A ∘L (ContinuousLinearMap.id ℝ _ + t • (K ∘L B)) := by
    have hx (u : Point d) : A (K u) = u := DFunLike.congr_fun h u
    apply ContinuousLinearMap.ext
    intro x
    simp [hx]
  simp_rw [he,det_comp]
  exact (det_deriv_identity (K ∘L B)).const_mul _

theorem jacobi (A B K : End d) (h : A ∘L K = ContinuousLinearMap.id ℝ _) :
    fderiv ℝ (fun L : End d => L.det) A B = A.det * tr (K ∘L B) := by
  let G := fun t : ℝ => A + t • B
  have hg : HasDerivAt G B 0 := by
    simpa [G] using (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A)
  have hd := (smooth_det.differentiable (by simp) (G 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have he := hd.unique (det_deriv A B K h)
  rw [show G 0 = A by unfold G; rw [zero_smul ℝ B, add_zero]] at he
  exact he

end NavierStokes.Domain.Piola
