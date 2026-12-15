module

public import NavierStokes.Spaces.HKernel
public import NavierStokes.Spaces.SmoothGradient
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Compactly supported smooth solenoidal fields
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

/-- A pointwise solenoidal test field supported strictly inside the domain. -/
def smoothSolenoidal (D : Domain d) : Submodule ℝ D.Velocity where
  carrier := {u | ∃ F : Point d → Point d, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
    tsupport F ⊆ D.carrier ∧ ⇑u =ᵐ[D.bulk] F ∧
    ∀ x, (∑ i, fderiv ℝ (fun z => F z i) x (axis i)) = 0}
  zero_mem' := by
    refine ⟨0,contDiff_zero_fun,.zero,by simp,Lp.coeFn_zero _ _ _,fun x => ?_⟩
    simp
  add_mem' := by
    rintro u v ⟨F,hF,hc,hs,hu,hd⟩ ⟨G,hG,hc',hs',hv,hd'⟩
    refine ⟨F+G,hF.add hG,hc.add hc',(tsupport_add F G).trans (union_subset hs hs'),
      (Lp.coeFn_add _ _).trans (hu.add hv),fun x => ?_⟩
    have he (i : Fin d) :
        fderiv ℝ (fun z => (F+G) z i) x =
          fderiv ℝ (fun z => F z i) x + fderiv ℝ (fun z => G z i) x :=
      fderiv_add ((contDiff_euclidean.mp hF i).differentiable (by simp) _)
        ((contDiff_euclidean.mp hG i).differentiable (by simp) _)
    simp only [he,add_apply,Finset.sum_add_distrib,hd,hd',add_zero]
  smul_mem' := by
    rintro c u ⟨F,hF,hc,hs,hu,hd⟩
    refine ⟨c • F,contDiff_const.smul hF,hc.smul_left,(tsupport_smul_subset_right (fun _ => c) F).trans hs,
      (Lp.coeFn_smul _ _).trans (hu.fun_comp (c • ·)),fun x => ?_⟩
    have he (i : Fin d) :
        fderiv ℝ (fun z => (c • F) z i) x =
          c • fderiv ℝ (fun z => F z i) x :=
      fderiv_const_smul ((contDiff_euclidean.mp hF i).differentiable (by simp) _) c
    simp only [he,smul_apply,← Finset.smul_sum,hd,smul_zero]

theorem compactSolenoidal_test {F : Point d → Point d}
    (hF : ContDiff ℝ ∞ F) (hs : tsupport F ⊆ D.carrier)
    (hd : ∀ x, (∑ i, fderiv ℝ (fun z => F z i) x (axis i)) = 0)
    {ψ : Point d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ⟪gradient ψ x, F x⟫ ∂D.bulk) = 0 := by
  rw [bulk,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (f := F) (fun h => hx (hs h)),inner_zero_right])]
  have hi (i : Fin d) : ContDiff ℝ ∞ (fun z => F z i) := contDiff_euclidean.mp hF i
  let f := fun (i : Fin d) x => F x i * fderiv ℝ ψ x (axis i)
  let g := fun (i : Fin d) x => fderiv ℝ (fun z => F z i) x (axis i) * ψ x
  have hfi (i : Fin d) : Integrable (f i) :=
    ((hi i).continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _).mul_left
  have hgi (i : Fin d) : Integrable (g i) :=
    ((((hi i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hibp (i : Fin d) : (∫ x, f i x) = -∫ x, g i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hgi i) (hfi i)
      (((hi i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ => (hi i).differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)
  have eq (x : Point d) : ⟪gradient ψ x,F x⟫ = ∑ i, f i x := by
    rw [inner_gradient_left]
    conv_lhs => rw [← sum_axis (F x), map_sum]
    simp only [f,map_smul,smul_eq_mul]
  simp only [eq]
  rw [integral_finsetSum _ (fun i _ => hfi i)]
  simp only [hibp,Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun i _ => hgi i)]
  simp only [g,← Finset.sum_mul,hd,zero_mul,integral_zero,neg_zero]

theorem smoothSolenoidal_subset_V (D : Domain d) : (D.smoothSolenoidal : Set D.Velocity) ⊆ D.V := by
  rintro u ⟨F,hF,hc,hs,hu,hd⟩
  constructor
  · apply (Submodule.mem_orthogonal _ _).mpr
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨ψ,hψ,hc',_,he⟩ := hg
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (compactSolenoidal_test hF hs hd hψ hc')
      filter_upwards [he,hu] with x h h'
      rw [h,h']
    | zero => rw [inner_zero_left]
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]
  · have hm (i : Fin d) : MemLp (fun x => fderiv ℝ F x (axis i)) 2 D.bulk :=
      D.continuous_mem_bulk ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
    let g : D.Derivs (Point d) := WithLp.toLp 2 (fun i => (hm i).toLp _)
    have hr : D.Represents (WithLp.toLp 2 (u,g)) F := ⟨hF,hu,fun i => (hm i).coeFn_toLp⟩
    exact ⟨g,hr.hasGrad,subset_closure ⟨F,hr,hc,hs⟩⟩

theorem smoothSolenoidal_closure_subset_H (D : Domain d) :
    closure (D.smoothSolenoidal : Set D.Velocity) ⊆ D.H :=
  (closure_mono D.smoothSolenoidal_subset_V).trans D.closure_V_subset_H

theorem smoothPush_mem_smoothSolenoidal (D : Domain d) {u v : D.Velocity} (hu : u ∈ D.H)
    {Φ : Point d → Point d} {ρ : Point d → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : tsupport (D.smoothPush u Φ ρ) ⊆ D.carrier)
    (hv : ⇑v =ᵐ[D.bulk] D.smoothPush u Φ ρ) : v ∈ D.smoothSolenoidal :=
  ⟨_, D.smoothPush_contDiff u hΦ hρ, D.smoothPush_compact u hΦ hc, hs, hv,
    D.smoothPush_div u hΦ hρ hu⟩

end NavierStokes.Domain
