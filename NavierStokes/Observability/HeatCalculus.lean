module

public import NavierStokes.Spaces.GaussGlobal
public import NavierStokes.Spaces.Flatten
public import NavierStokes.Spaces.KernelError
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar differential operators for the heat equation

The Laplacian is the divergence of the gradient. We record the
integration sign of the divergence directly from the wall formula so
that no unknown boundary terms are discarded.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {f u : Point d → ℝ} {F G : Point d → Point d}

/-- Spatial divergence in the fixed Euclidean orthonormal basis. -/
def div (F : Point d → Point d) (x : Point d) :=
  ∑ i, ⟪fderiv ℝ F x (axis i),axis i⟫

/-- Positive-sign convention ∑ ∂ᵢ² for the Laplace operator. -/
def lap (f : Point d → ℝ) := div (gradient f)

/-- Spatial Hessian, with a directional derivative in the first slot. -/
def hess (f : Point d → ℝ) (x v w : Point d) :=
  ⟪fderiv ℝ (gradient f) x v,w⟫

theorem grad_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  (toDual ℝ (Point d)).symm.contDiff.comp (h.fderiv_right (by simp))

theorem div_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (div F) :=
  ContDiff.sum fun i _ => (((h.fderiv_right (by simp)).clm_apply
    (contDiff_const (c := axis i))).inner ℝ contDiff_const)

theorem lap_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  div_smooth (grad_smooth h)

theorem hess_eq (h : ContDiff ℝ ∞ f) (x v w : Point d) :
    hess f x v w = fderiv ℝ (fderiv ℝ f) x v w := by
  let L := (toDual ℝ (Point d)).symm.toContinuousLinearMap
  change ⟪fderiv ℝ (L ∘ fderiv ℝ f) x v,w⟫ = _
  rw [fderiv_comp x L.differentiableAt ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x),
    L.fderiv,ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun ((toDual ℝ (Point d)).apply_symm_apply (fderiv ℝ (fderiv ℝ f) x v)) w

theorem hess_comm (h : ContDiff ℝ ∞ f) (x v w : Point d) :
    hess f x v w = hess f x w v := by
  rw [hess_eq h,hess_eq h]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem div_add (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : Point d) :
    div (F + G) x = div F x + div G x := by
  simp only [div,fderiv_add (hF.differentiable (by simp) x) (hG.differentiable (by simp) x),
    add_apply,inner_add_left,Finset.sum_add_distrib]

theorem div_smul (hf : ContDiff ℝ ∞ f) (hG : ContDiff ℝ ∞ G) (x : Point d) :
    div (fun y => f y • G y) x = f x * div G x + fderiv ℝ f x (G x) := by
  simp only [div,fderiv_fun_smul (hf.differentiable (by simp) x) (hG.differentiable (by simp) x),
    add_apply,smul_apply,inner_add_left,real_inner_smul_left,
    ContinuousLinearMap.smulRight_apply,Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Domain.sum_axis (G x),map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,mul_comm]
    simp [axis,EuclideanSpace.inner_single_right]

/-- Divergence theorem in the normalization of the domain surface measure. -/
theorem div_integral [NeZero d] (D : Domain d) (hF : ContDiff ℝ ∞ F) :
    (Area.surfaceScale d : ℝ) * ∫ x, div F x ∂D.bulk =
      ∫ x, ⟪D.normal x,F x⟫ ∂D.surface := by
  let f := fun (i : Fin d) x => ⟪F x,axis i⟫
  have hf (i) : ContDiff ℝ ∞ (f i) := hF.inner ℝ contDiff_const
  have hD (i) (x) : fderiv ℝ (f i) x (axis i) = ⟪fderiv ℝ F x (axis i),axis i⟫ := by
    unfold f
    rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) x) (differentiableAt_const _),
      fderiv_fun_const]
    simp
  have hi (i) : Integrable (fun x => ⟪fderiv ℝ F x (axis i),axis i⟫) D.bulk := by
    have hc : Continuous (fun x => ⟪fderiv ℝ F x (axis i),axis i⟫) :=
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const
    exact (hc.continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure
  have hw (i) : Integrable (fun x => f i x * ⟪D.normal x,axis i⟫) D.surface := by
    have ht : HasCompactSupport (fun x => f i x * ⟪D.normalExtension x,axis i⟫) :=
      (D.normalExtension_compact.comp_left (g := fun v => ⟪v,axis i⟫) (by simp)).mul_left
    have hm := ((hf i).continuous.mul
      (D.normalExtension_smooth.continuous.inner (continuous_const (y := axis i)))
      ).integrable_of_hasCompactSupport (μ := D.surface) ht
    exact hm.congr (D.ae_boundary.mono fun x hx => by simp only [Pi.mul_apply,D.normalExtension_eq hx])
  unfold div
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  have he (i) : (Area.surfaceScale d : ℝ) * (∫ x, ⟪fderiv ℝ F x (axis i),axis i⟫ ∂D.bulk) =
      ∫ x, f i x * ⟪D.normal x,axis i⟫ ∂D.surface := by
    simp_rw [← hD]
    exact (Domain.Gauss.integral_direction D (hf i) _).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hw i)]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change (∑ i, f i x * ⟪D.normal x,axis i⟫) = ⟪D.normal x,F x⟫
  conv_rhs => rw [← Domain.sum_axis (F x)]
  simp only [inner_sum,real_inner_smul_right,f]
  exact Finset.sum_congr rfl fun i _ => by simp [axis,EuclideanSpace.inner_single_right]

theorem div_nonneg [NeZero d] (D : Domain d) (hF : ContDiff ℝ ∞ F)
    (hw : ∀ x ∈ frontier D.carrier, 0 ≤ ⟪D.normal x,F x⟫) :
    0 ≤ ∫ x, div F x ∂D.bulk := by
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < Area.surfaceScale d from
    NNReal.coe_pos.mpr (Area.surfaceScale_pos d))
  rw [div_integral D hF]
  exact integral_nonneg_of_ae (D.ae_boundary.mono hw)

/-- A smooth function which vanishes on the wall has no tangential
derivative there. Use an actual curve in the wall. -/
theorem wall_tangent (hf : ContDiff ℝ ∞ f) (hz : ∀ x ∈ frontier D.carrier, f x = 0)
    {x : Point d} (hx : x ∈ frontier D.carrier) {v : Point d} (hv : ⟪D.normal x,v⟫ = 0) :
    fderiv ℝ f x v = 0 := by
  obtain ⟨G⟩ := Domain.flatChart_exists hx
  have ht : (0 : Point d) ∈ G.e.target := G.origin ▸ G.e.map_source G.center
  have h0 : G.e.symm 0 = x := by rw [← G.origin,G.e.left_inv G.center]
  have hi : HasFDerivAt G.e.symm (ContinuousLinearMap.id ℝ _) 0 :=
    G.e.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ _) ht
      (by rw [h0]; exact G.derivative)
  let r := fun t : ℝ => t • v
  have hr : HasDerivAt r v 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hr₀ : r 0 = 0 := zero_smul ℝ v
  have hγ : HasDerivAt (G.e.symm ∘ r) v 0 :=
    (show HasFDerivAt G.e.symm (ContinuousLinearMap.id ℝ _) (r 0) by rwa [hr₀]
      ).comp_hasDerivAt 0 hr
  have hF : HasDerivAt (f ∘ (G.e.symm ∘ r)) (fderiv ℝ f x v) 0 := by
    have h := ((hf.differentiable (by simp) ((G.e.symm ∘ r) 0)).hasFDerivAt.comp_hasDerivAt
      0 hγ)
    simpa only [Function.comp_apply,hr₀,h0] using h
  have he : (f ∘ (G.e.symm ∘ r)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hr.continuousAt.preimage_mem_nhds
      (G.e.open_target.mem_nhds (show r 0 ∈ G.e.target by rwa [hr₀]))] with t ht'
    apply hz
    apply (G.wall _ (G.e.map_target ht')).mpr
    rw [G.e.right_inv ht',show r t = t • v from rfl,real_inner_smul_right,hv,mul_zero]
  exact hF.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem wall_gradient (hf : ContDiff ℝ ∞ f) (hz : ∀ x ∈ frontier D.carrier, f x = 0)
    {x : Point d} (hx : x ∈ frontier D.carrier) :
    gradient f x = ⟪gradient f x,D.normal x⟫ • D.normal x := by
  have hn := D.normal_unit hx
  have hv : ⟪D.normal x,gradient f x - ⟪gradient f x,D.normal x⟫ • D.normal x⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
      one_pow,mul_one,real_inner_comm,sub_self]
  have hh := wall_tangent hf hz hx hv
  rw [← inner_gradient_left] at hh
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← sq_eq_zero_iff,← real_inner_self_eq_norm_sq,inner_sub_left,hh,
    real_inner_smul_left,hv,mul_zero,sub_zero]

end NavierStokes.Observability.Heat
