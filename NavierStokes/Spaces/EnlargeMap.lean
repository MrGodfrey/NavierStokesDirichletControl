module

public import NavierStokes.Spaces.InwardFlow
public import NavierStokes.Spaces.Ball
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Pullback of a smooth fluid domain by a small deformation -/

@[expose] public section

open Set Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology NNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (e : Point d ≃ₜ Point d)

def pullNormal (x : Point d) : Point d :=
  (toDual ℝ (Point d)).symm ((toDual ℝ (Point d) (D.normal (e x))).comp (fderiv ℝ e x))

theorem pullNormal_eq {x : Point d} {ρ : Point d → ℝ}
    (he : DifferentiableAt ℝ e x) (hρ : DifferentiableAt ℝ ρ (e x))
    (hn : D.normal (e x) = ‖gradient ρ (e x)‖⁻¹ • gradient ρ (e x)) :
    D.pullNormal e x = ‖gradient ρ (e x)‖⁻¹ • gradient (ρ ∘ e) x := by
  apply (toDual ℝ (Point d)).injective
  rw [pullNormal,LinearIsometryEquiv.apply_symm_apply,hn,map_smul, map_smul,
    toDual_gradient,toDual_gradient,fderiv_comp x hρ he,ContinuousLinearMap.smul_comp]

def pullDomain (hs : ContDiff ℝ ∞ e) (hi : ∀ x, (fderiv ℝ e x).IsInvertible) :
    Domain d where
  carrier := e ⁻¹' D.carrier
  isOpen := D.isOpen.preimage e.continuous
  connected := by rw [← e.image_symm]; exact D.connected.image _ e.symm.continuous.continuousOn
  bounded := by
    rw [← e.image_symm]
    exact (D.compact_closure.image e.symm.continuous).isBounded.subset
      (image_mono subset_closure)
  normal x := ‖D.pullNormal e x‖⁻¹ • D.pullNormal e x
  charts := by
    rw [← e.preimage_frontier]
    intro x hx
    obtain ⟨U,ρ,ho,hxU,hρ,hneg,hwall⟩ := D.charts (e x) hx
    refine ⟨e ⁻¹' U,ρ ∘ e,ho.preimage e.continuous,hxU,
      hρ.comp hs.contDiffOn (mapsTo_preimage _ _),fun y hy => hneg (e y) hy,?_⟩
    intro y hy
    obtain ⟨hz,hg,hn⟩ := hwall (e y) ⟨hy.1,hy.2⟩
    have hd := (hρ.contDiffAt (ho.mem_nhds (show e y ∈ U from hy.1))).differentiableAt
      (by simp)
    have hdy := hs.differentiable (by simp) y
    refine ⟨hz,?_,?_⟩
    · intro hzero
      apply hg
      apply (toDual ℝ (Point d)).injective
      rw [toDual_gradient,map_zero]
      have hz' := congrArg (toDual ℝ (Point d)) hzero
      rw [toDual_gradient,map_zero,fderiv_comp y hd hdy] at hz'
      ext v
      obtain ⟨w,rfl⟩ := (hi y).surjective v
      exact DFunLike.congr_fun hz' w
    · rw [D.pullNormal_eq e hdy hd hn,norm_smul,Real.norm_of_nonneg (by positivity),
        mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hg)),
        mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem perturbation_homeomorph {W : E → E} (hdW : Differentiable ℝ W)
    (hb : ∀ x, ‖fderiv ℝ W x‖ ≤ 1/2) :
    ∃ e : E ≃ₜ E, ⇑e = fun x => x + W x := by
  let f := fun x => x + W x
  let L := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn f (L : E →L[ℝ] E) univ (1/2) := by
    intro x hx y hy
    have hd := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hdW x)
      (fun x _ => hb x) hy hx
    change ‖x + W x - (y + W y) - (x-y)‖ ≤ _
    rw [show x + W x - (y + W y) - (x-y) = W x - W y by abel]
    simpa only [Pi.smul_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hd
  have hsmall : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    right
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id]
    norm_num
  exact ⟨ha.toHomeomorph f hsmall,rfl⟩

/-- Small perturbations with globally bounded derivative are global homeomorphisms. -/
theorem small_perturbation {W : E → E} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ e : E ≃ₜ E, (∀ x, e x = x + δ • W x) ∧
      ContDiff ℝ ∞ e ∧ ∀ x, (fderiv ℝ e x).IsInvertible := by
  let I := ContinuousLinearMap.id ℝ E
  have hi : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hi.eventually_nhds
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  have ht : Tendsto (fun δ : ℝ => |δ| * C) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => |δ| * C) := continuous_id.abs.mul continuous_const
    simpa only [abs_zero,zero_mul] using (h.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0:ℝ) < 1/2)))] with δ hδ
  let f := fun x => x + δ • W x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.smul hs)
  have hdW : Differentiable ℝ (δ • W) := (hs.differentiable (by simp)).const_smul δ
  have hb (x : E) : ‖fderiv ℝ (δ • W) x‖ < min ε (1/2) := by
    rw [fderiv_const_smul (hs.differentiable (by simp) x),norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg δ)).trans_lt hδ
  obtain ⟨e,he'⟩ := perturbation_homeomorph hdW fun x => (hb x).le.trans (min_le_right _ _)
  have heq : ⇑e = f := he'
  refine ⟨e,fun x => congrFun heq x,heq.symm ▸ hf,fun x => ?_⟩
  have hd : HasFDerivAt f (I + fderiv ℝ (δ • W) x) x :=
    (hasFDerivAt_id x).add (hdW x).hasFDerivAt
  have hdi : fderiv ℝ e x = I + fderiv ℝ (δ • W) x := by rw [heq,hd.fderiv]
  have hsmall : dist (fderiv ℝ e x) I < ε := by
    rw [hdi,dist_eq_norm,add_sub_cancel_left]
    exact (hb x).trans_le (min_le_left _ _)
  exact he hsmall

end NavierStokes.Domain
