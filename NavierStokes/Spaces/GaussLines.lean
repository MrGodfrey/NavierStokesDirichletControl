module

public import NavierStokes.Spaces.GaussDet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal coordinates for a directional flux computation
-/

@[expose] public section

open MeasureTheory Set Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.Gauss

variable {d : ℕ} {n : Point d}

def proj (n : Point d) : Point d →L[ℝ] Plane n := (Plane n).orthogonalProjectionOnto

def line (w : Plane n) (t : ℝ) : Point d := w.val + t • n

theorem proj_val (hn : ‖n‖ = 1) (x : Point d) :
    (proj n x).val = x - ⟪n,x⟫ • n := by
  change (ℝ ∙ n)ᗮ.starProjection x = _
  rw [starProjection_orthogonal, sub_apply,ContinuousLinearMap.id_apply,starProjection_unit_singleton ℝ hn]

theorem split (hn : ‖n‖ = 1) (x : Point d) : line (proj n x) ⟪n,x⟫ = x := by
  rw [line,proj_val hn,sub_add_cancel]

theorem height_line (hn : ‖n‖ = 1) (w : Plane n) (t : ℝ) : ⟪n,line w t⟫ = t := by
  rw [line,inner_add_right,perpendicular,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  simp

theorem proj_line (hn : ‖n‖ = 1) (w : Plane n) (t : ℝ) : proj n (line w t) = w := by
  apply Subtype.ext
  rw [proj_val hn,height_line hn,line,add_sub_cancel_right]

def combine (hn : ‖n‖ = 1) : WithLp 2 (Plane n × ℝ) ≃ₗᵢ[ℝ] Point d where
  toFun p := line p.fst p.snd
  invFun x := WithLp.toLp 2 (proj n x,⟪n,x⟫)
  left_inv p := by
    change WithLp.toLp 2 (proj n (line p.fst p.snd),⟪n,line p.fst p.snd⟫) = p
    rw [proj_line hn,height_line hn]
    rfl
  right_inv x := split hn x
  map_add' p q := by
    change p.fst.val + q.fst.val + (p.snd + q.snd) • n = _
    rw [add_smul,line,line]
    abel
  map_smul' c p := by
    change c • p.fst.val + (c * p.snd) • n = c • line p.fst p.snd
    rw [line,smul_add,smul_smul]
  norm_map' p := by
    change ‖line p.fst p.snd‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),line,norm_add_sq_real,
      real_inner_smul_right,real_inner_comm n p.fst.val,perpendicular,norm_smul,hn,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

def cylinder (n : Point d) : Plane n × ℝ → Point d := fun p => line p.1 p.2

theorem volume_cylinder (hn : ‖n‖ = 1) : MeasurePreserving (cylinder n) :=
  (combine hn).measurePreserving.comp
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (Plane n) ℝ).symm

theorem cylinder_embedding (hn : ‖n‖ = 1) : MeasurableEmbedding (cylinder n) :=
  (combine hn).toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 _).measurableEmbedding

theorem integral_cylinder (hn : ‖n‖ = 1) {f : Point d → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ w : Plane n, ∫ t : ℝ, f (line w t) := by
  rw [← (volume_cylinder hn).integral_comp (cylinder_embedding hn) f]
  exact integral_prod _ (((volume_cylinder hn).integrable_comp hf.aestronglyMeasurable).mpr hf)

end NavierStokes.Domain.Gauss
