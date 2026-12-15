module

public import NavierStokes.Spaces.TangentEnergy
public import NavierStokes.Spaces.ZeroExtend
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-!
# Integration by parts in the variable-radius averaging kernel

No division by the radius occurs, so the identity also holds at the wall.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {k f : Point d → ℝ}

private theorem tangent_ibp_aux (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hf : ContDiff ℝ ∞ f) (v : Point d) (a : ℝ) :
    (∫ y, k y * fderiv ℝ f y (v + a • y)) =
      ∫ y, (-(fderiv ℝ k y (v + a • y) + d * a * k y)) * f y := by
  let w := fun y : Point d => v + a • y
  let c := fun (i : Fin d) (y : Point d) => w y i
  let g := fun (i : Fin d) (y : Point d) => k y * c i y
  have hw : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_id.const_smul a)
  have hC (i) : ContDiff ℝ ∞ (c i) := contDiff_euclidean.mp hw i
  have hg (i) : ContDiff ℝ ∞ (g i) := hk.mul (hC i)
  have hcg (i) : HasCompactSupport (g i) := hc.mul_right
  have hd (i) (y) : fderiv ℝ (c i) y (axis i) = a := by
    let P : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
    have h : HasFDerivAt (c i) (P.comp (a • ContinuousLinearMap.id ℝ _)) y :=
      P.hasFDerivAt.comp y (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a).const_add v)
    rw [h.fderiv]
    simp [P,axis]
  have hs (y) : (∑ i, g i y * fderiv ℝ f y (axis i)) = k y * fderiv ℝ f y (w y) := by
    conv_rhs => rw [← sum_axis (w y),map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,← mul_assoc]
  have ht (y) : (∑ i, fderiv ℝ (g i) y (axis i) * f y) =
      (fderiv ℝ k y (w y) + d * a * k y) * f y := by
    rw [← Finset.sum_mul]
    congr 1
    have he (i) : fderiv ℝ (g i) y (axis i) =
        (w y i) * fderiv ℝ k y (axis i) + a * k y := by
      unfold g
      rw [fderiv_fun_mul (hk.differentiable (by simp) y) ((hC i).differentiable (by simp) y)]
      simp only [add_apply,smul_apply,hd,smul_eq_mul,c]
      ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    conv_rhs => rw [← sum_axis (w y),map_sum]
    simp only [map_smul,smul_eq_mul,mul_assoc]
  have hl (i) : Integrable (fun y => g i y * fderiv ℝ f y (axis i)) :=
    ((hg i).continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (hcg i).mul_right
  have hr (i) : Integrable (fun y => fderiv ℝ (g i) y (axis i) * f y) :=
    ((((hg i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hf.continuous
      ).integrable_of_hasCompactSupport ((hcg i).fderiv_apply ℝ _).mul_right
  change (∫ y, k y * fderiv ℝ f y (w y)) =
    ∫ y, (-(fderiv ℝ k y (w y) + d * a * k y)) * f y
  simp_rw [← hs,neg_mul,← ht]
  rw [integral_neg,integral_finsetSum _ (fun i _ => hl i),
    integral_finsetSum _ (fun i _ => hr i),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hr i) (hl i)
      (((hg i).continuous.mul hf.continuous).integrable_of_hasCompactSupport (hcg i).mul_right)
      (fun y _ => (hg i).differentiable (by simp) y)
      (fun y _ => hf.differentiable (by simp) y)

theorem tangent_ibp (hk : ContDiff ℝ ∞ k) (hkc : tsupport k ⊆ TangentRadius.ballSet d)
    (hf : ContDiff ℝ ∞ f) (x v : Point d) (r a : ℝ) :
    (∫ y in TangentRadius.ballSet d, k y * fderiv ℝ f (x + r • y) (v + a • y) * r) =
      ∫ y in TangentRadius.ballSet d,
        (-(fderiv ℝ k y (v + a • y) + d * a * k y)) * f (x + r • y) := by
  have hc : HasCompactSupport k :=
    TangentRadius.ballCompact.of_isClosed_subset (isClosed_tsupport _) hkc
  let g := fun y : Point d => f (x + r • y)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hd (y) : k y * fderiv ℝ f (x + r • y) (v + a • y) * r =
      k y * fderiv ℝ g y (v + a • y) := by
    have H : HasFDerivAt g
        ((fderiv ℝ f (x + r • y)).comp (r • ContinuousLinearMap.id ℝ _)) y :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp y
        (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x)
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_eq_mul]
    ring
  simp_rw [hd]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, tangent_ibp_aux hk hc hg,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro y hy
    have ht : y ∉ tsupport k := fun h => hy (hkc h)
    simp [image_eq_zero_of_notMem_tsupport ht,fderiv_of_notMem_tsupport ℝ ht]
  · intro y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport k from fun h => hy (hkc h))]

end NavierStokes.Domain
