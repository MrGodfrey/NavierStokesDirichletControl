module

public import NavierStokes.Spaces.ExtensionGrid
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Cancellation of graph area against the projection of the normal
-/

@[expose] public section

open Set Filter MeasureTheory Submodule Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.Gauss

variable {d : ℕ} {n N : Point d}

abbrev Plane (n : Point d) := (ℝ ∙ n)ᗮ

theorem perpendicular (w : Plane n) : ⟪n,w.val⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp w.property

theorem graph_normDet (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (hp : 0 < ⟪N,n⟫)
    (A : Plane n →ₗ[ℝ] Point d) (q : Plane n → ℝ)
    (ha : ∀ w : Plane n, A w = w.val + q w • n)
    (ht : ∀ w, ⟪N,A w⟫ = 0) : A.normDet * ⟪N,n⟫ = 1 := by
  let b := stdOrthonormalBasis ℝ (Plane n)
  let a := fun i => q (b i)
  have hg : Matrix.gram ℝ (fun i => A (b i)) =
      1 + Matrix.replicateCol Unit a * Matrix.replicateRow Unit a := by
    ext i j
    have h : ⟪(b i).val,(b j).val⟫ = if i = j then (1 : ℝ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    rw [gram_apply,ha,ha,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,perpendicular,real_inner_comm n (b i).val,perpendicular,h]
    simp [Matrix.mul_apply,Matrix.one_apply,a]
  have hd : A.normDet ^ 2 = 1 + ∑ i, a i ^ 2 := by
    have h := A.normDet_sq_eq_det_gram b
    rw [hg,Matrix.det_one_add_replicateCol_mul_replicateRow] at h
    simpa [dotProduct,sq] using h
  let w : Plane n := ⟨N - ⟪N,n⟫ • n,by
    rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,real_inner_comm n N]
    simp⟩
  have he (i) : ⟪w,b i⟫ = -(a i * ⟪N,n⟫) := by
    have H := ht (b i)
    rw [ha,inner_add_right,real_inner_smul_right] at H
    change ⟪N - ⟪N,n⟫ • n,(b i).val⟫ = _
    rw [inner_sub_left,real_inner_smul_left,perpendicular,mul_zero,sub_zero]
    exact eq_neg_of_add_eq_zero_left H
  have hw : ‖w‖^2 = 1 - ⟪N,n⟫^2 := by
    change ‖N - ⟪N,n⟫ • n‖^2 = _
    rw [norm_sub_sq_real,norm_smul,hN,hn,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
    ring
  have H := b.sum_sq_inner_left w
  simp only [he,neg_sq,mul_pow,← Finset.sum_mul,hw] at H
  rw [← sq_eq_sq₀ (mul_nonneg A.normDet_nonneg hp.le) zero_le_one,mul_pow,hd,add_mul,H]
  ring

end NavierStokes.Domain.Gauss
