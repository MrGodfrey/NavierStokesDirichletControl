module

public import NavierStokes.Layers.CollarJacobi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Pointwise Piola transformation of the divergence

Only germs of the change of coordinates and the two fields are needed.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.Piola

variable {d : ℕ}

def div (u : Point d → Point d) (x : Point d) := tr (fderiv ℝ u x)

theorem tr_conj (A K B : End d) (hr : A ∘L K = ContinuousLinearMap.id ℝ _) :
    tr (K ∘L B ∘L A) = tr B := by
  rw [← ContinuousLinearMap.comp_assoc,tr_comp,← ContinuousLinearMap.comp_assoc,hr]
  rfl

theorem tr_rank (K : End d) (a : Point d →L[ℝ] ℝ) (v : Point d) :
    tr (K ∘L a.smulRight v) = a (K v) := by
  have he : K ∘L a.smulRight v = a.smulRight (K v) := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [he,tr_smulRight]

theorem trace_balance (A K B C : End d) (H : Point d →L[ℝ] End d)
    (u v : Point d) (hr : A ∘L K = ContinuousLinearMap.id ℝ _)
    (hl : K ∘L A = ContinuousLinearMap.id ℝ _)
    (he : A.det • v = A u)
    (hd : A.det • (C ∘L A) +
      ((fderiv ℝ (fun L : End d => L.det) A) ∘L H).smulRight v = A ∘L B + H u) :
    A.det * tr C = tr B := by
  have hu : u = A.det • K v := by
    rw [← map_smul,he]
    exact (DFunLike.congr_fun hl u).symm
  have h := congrArg (fun F : End d => tr (K ∘L F)) hd
  rw [ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul,
    map_add,map_add,map_smul,smul_eq_mul,tr_conj A K C hr,tr_rank,ContinuousLinearMap.comp_apply,
    jacobi A _ K hr,← ContinuousLinearMap.comp_assoc,hl,hu,map_smul,
    ContinuousLinearMap.comp_smul,map_smul,smul_eq_mul] at h
  exact add_right_cancel h

theorem transport {φ U V : Point d → Point d} {x : Point d}
    (hφ : ContDiffAt ℝ ∞ φ x) (hu : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ V (φ x)) (K : End d)
    (hr : fderiv ℝ φ x ∘L K = ContinuousLinearMap.id ℝ _)
    (hl : K ∘L fderiv ℝ φ x = ContinuousLinearMap.id ℝ _)
    (he : ∀ᶠ z in 𝓝 x, (fderiv ℝ φ z).det • V (φ z) = fderiv ℝ φ z (U z)) :
    (fderiv ℝ φ x).det * div V (φ x) = div U x := by
  have h := hφ.differentiableAt (by simp)
  have ha := (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hj := smooth_det.differentiable (by simp) (fderiv ℝ φ x)
  have hd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (f₁ := fun z => ((fun L : End d => L.det) ∘ fderiv ℝ φ) z • (V ∘ φ) z)
    (f := fun z => fderiv ℝ φ z (U z)) he
  have hsym : (fderiv ℝ (fderiv ℝ φ) x).flip (U x) = fderiv ℝ (fderiv ℝ φ) x (U x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hφ.isSymmSndFDerivAt (by simp)).eq v (U x)
  rw [fderiv_fun_smul (hj.comp x ha) (hv.comp x h),fderiv_clm_apply ha hu,
    fderiv_comp x hv h,fderiv_comp x hj ha,hsym] at hd
  exact trace_balance _ K _ _ (fderiv ℝ (fderiv ℝ φ) x) _ (V (φ x)) hr hl
    he.self_of_nhds hd

end NavierStokes.Domain.Piola
