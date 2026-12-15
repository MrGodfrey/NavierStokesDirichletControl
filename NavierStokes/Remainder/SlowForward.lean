module

public import NavierStokes.Remainder.SlowGraph
public import NavierStokes.Linear.Drifts
import Mathlib.Tactic.Abel

/-! # Pointwise representative of the forward drift -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain Domain.High Stress

variable {d : ℕ} {D : Domain d} (B : Background d) {t : ℝ} {v : D.VGraph}
    {W : Point d → Point d}

def slice (t : ℝ) (x : Point d) := B.field (t,x)

theorem slice_smooth (t : ℝ) : ContDiff ℝ ∞ (B.slice t) :=
  B.smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem prodDeriv_ae (t : ℝ) (v : D.VGraph) (l i j : Fin d) :
    ∀ᵐ x ∂D.bulk, productDeriv D (B.col l t) i j v x =
      B.slice t x l * v.val.snd j x i + (fderiv ℝ (B.slice t) x (axis j)) l * D.VEmbed v x i := by
  let a := B.col l t
  let a' := Smooth.D (axis j) a
  filter_upwards [coeffL2_ae a (gradL D i j v),coeffL2_ae a' (valL D i v),
    gradL_ae D i j v,valL_ae D i v,Lp.coeFn_add (coeffL2 D a (gradL D i j v))
      (coeffL2 D a' (valL D i v))] with x ha ha' hg hv hs
  have he : a'.val x = (fderiv ℝ (B.slice t) x (axis j)) l := by
    change fderiv ℝ (fun y => B.slice t y l) x (axis j) = _
    rw [axis_component_deriv ((B.slice_smooth t).differentiable (by simp) x)]
    simp [axis,EuclideanSpace.inner_single_right]
  change (coeffL2 D a (gradL D i j v) + coeffL2 D a' (valL D i v)) x = _
  rw [hs,Pi.add_apply,ha,ha',hg,hv,he]
  rfl

private theorem column_sum (A : Point d →L[ℝ] Point d) (w : Point d) (i : Fin d) :
    ∑ j, (A (axis j)) i * w j = (A w) i := by
  let e := EuclideanSpace.proj (𝕜 := ℝ) i
  change _ = e (A w)
  conv_rhs => rw [← sum_axis w,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

variable [NeZero d]

theorem forward_coordinate (ha : D.SmoothSolenoidal (B.slice t)) (v : D.VGraph) (i : Fin d) :
    ∀ᵐ x ∂D.bulk, B.forward D t v x i = D.VEmbed v x i -
      (∑ j, B.slice t x j * v.val.snd j x i) - (fderiv ℝ (B.slice t) x (D.VEmbed v x)) i := by
  let P := fun l r j => productDeriv D (B.col l t) r j v
  have h := D.componentBulk_ae i (B.forward D t v)
  rw [B.forward_component] at h
  have hd := D.divergence_ae (D.vToDirichlet v)
  rw [(D.divergence_eq_zero_iff (D.vToDirichlet v)).mpr v.property] at hd
  filter_upwards [h,Lp.coeFn_sub (valL D i v) (∑ j, (P j i j + P i j j)),
    Lp.coeFn_finsetSum Finset.univ (fun j => P j i j + P i j j),valL_ae D i v,
    ae_all_iff.mpr (fun j => Lp.coeFn_add (P j i j) (P i j j)),
    ae_all_iff.mpr (fun j => B.prodDeriv_ae t v j i j),
    ae_all_iff.mpr (fun j => B.prodDeriv_ae t v i j j),
    hd.symm.trans (Lp.coeFn_zero ℝ 2 D.bulk),ae_restrict_mem D.isOpen.measurableSet]
    with x hx hsub hsum hv hplus h₁ h₂ hz hm
  have hz' : ∑ j, v.val.snd j x j = 0 := hz
  have ht : ∑ j, (fderiv ℝ (B.slice t) x (axis j)) j = 0 := by
    rw [← Piola.tr_eq_sum,trace_fderiv ((B.slice_smooth t).differentiable (by simp) x)]
    exact ha.div _ hm
  rw [← hx,hsub,Pi.sub_apply,hsum,Finset.sum_apply,hv]
  simp only [hplus,Pi.add_apply,P,h₁,h₂,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hz',ht,zero_mul,add_zero,column_sum]
  change (D.VEmbed v x i) - _ = _
  ring

theorem forward_smooth_ae (ha : D.SmoothSolenoidal (B.slice t))
    (hv : D.Represents v.val W) :
    ⇑(B.forward D t v) =ᵐ[D.bulk] fun x =>
      W x - fderiv ℝ W x (B.slice t x) - fderiv ℝ (B.slice t) x (W x) := by
  filter_upwards [ae_all_iff.mpr (B.forward_coordinate ha v),hv.2.1,
    ae_all_iff.mpr hv.2.2] with x hx he hg
  apply PiLp.ext
  intro i
  rw [hx i,VEmbed_apply,he,PiLp.sub_apply,PiLp.sub_apply,← column_sum (fderiv ℝ W x)]
  simp only [hg,mul_comm]

end NavierStokes.Linear.Background
