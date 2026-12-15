module

public import NavierStokes.Linear.Temporal
public import NavierStokes.Stokes.NormalColumn
public import NavierStokes.Spaces.SmoothGradient
import Mathlib.Tactic.Abel

/-!
# Multiplication and integration by parts in each coordinate

The coefficient is an arbitrary smooth vector field. Its divergence
and trace are unrestricted. The vanishing boundary term comes from the
test velocity in the Dirichlet graph.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Domain.High Stress

variable {d : ℕ} (D : Domain d)

structure Background (d : ℕ) where
  field : SpaceTime d → Point d
  smooth : ContDiff ℝ ∞ field

namespace Background

variable (B : Background d)

def col (j : Fin d) (t : ℝ) : Coeff d :=
  ⟨fun x => B.field (t,x) j, (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    (B.smooth.comp (contDiff_const.prodMk contDiff_id))⟩

theorem col_smooth (j : Fin d) :
    ContDiff ℝ ∞ (fun z : SpaceTime d => (B.col j z.1).val z.2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp B.smooth

theorem partial_smooth (j i : Fin d) :
    ContDiff ℝ ∞ (fun z : SpaceTime d => (Smooth.D (axis i) (B.col j z.1)).val z.2) := by
  have he : ContDiff ℝ ∞ (Function.uncurry (fun x t => (B.col j t).val x)) :=
    (B.col_smooth j).comp (contDiff_snd.prodMk contDiff_fst)
  exact ((Pressure.param_deriv_smooth he).comp (contDiff_snd.prodMk contDiff_fst)).clm_apply
    contDiff_const

theorem smooth_multiplier {f : ℝ → Coeff d}
    (hf : ContDiff ℝ ∞ (fun z : SpaceTime d => (f z.1).val z.2)) :
    ContDiff ℝ ∞ (fun t => coeffL2 D (f t)) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (t : ℝ) => (f t).val)) := hf
  have he : (fun t => coeffL2 D (f t)) = D.mulFamily h := by
    funext t
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    exact (coeffL2_ae (f t) u).trans (D.mulFamily_ae h t u).symm
  rw [he]
  exact D.mulFamily_smooth h

end Background

def column (i : Fin d) : D.VGraph →L[ℝ] D.ScalarH1 :=
  D.componentH1L i ∘L D.vToDirichlet

def valL (i : Fin d) : D.VGraph →L[ℝ] D.Bulk ℝ :=
  D.componentBulk i ∘L D.massInclusion

def gradL (i j : Fin d) : D.VGraph →L[ℝ] D.Bulk ℝ :=
  D.projD j ∘L D.scalarDeriv ∘L column D i

theorem valL_ae (i : Fin d) (y : D.VGraph) :
    ⇑(valL D i y) =ᵐ[D.bulk] fun x => D.massInclusion y x i :=
  D.componentBulk_ae i _

theorem gradL_ae (i j : Fin d) (y : D.VGraph) :
    ⇑(gradL D i j y) =ᵐ[D.bulk] fun x => y.val.snd j x i :=
  D.componentBulk_ae i (y.val.snd j)

theorem column_ibp [NeZero d] (i j : Fin d) (y : D.VGraph) (u : D.ScalarH1) :
    ⟪u.val.fst,gradL D i j y⟫ + ⟪u.val.snd j,valL D i y⟫ = 0 := by
  let p := fun z : D.Jet ℝ => ⟪z.fst,gradL D i j y⟫ + ⟪z.snd j,valL D i y⟫
  have hc : Continuous p := by
    have hf : Continuous (fun z : D.Jet ℝ => z.fst) := WithLp.continuous_fst _ _ _
    have hs : Continuous (fun z : D.Jet ℝ => z.snd j) :=
      (D.projD j).continuous.comp (WithLp.continuous_snd _ _ _)
    exact (hf.inner (𝕜 := ℝ) continuous_const).add (hs.inner (𝕜 := ℝ) continuous_const)
  have hs : closure (D.smoothJets ℝ : Set (D.Jet ℝ)) ⊆ {z | p z = 0} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    rintro z ⟨F,hF,_⟩
    exact D.column_parts i j hF.1 hF.2.1 (hF.2.2 j) (D.vToDirichlet y)
  rw [D.closure_smoothJets] at hs
  exact hs u.property

def productDeriv (a : Coeff d) (i j : Fin d) : D.VGraph →L[ℝ] D.Bulk ℝ :=
  (coeffL2 D a ∘L gradL D i j) + (coeffL2 D (Smooth.D (axis j) a) ∘L valL D i)

theorem product_deriv (a : Coeff d) (i : Fin d) (v : D.VGraph) :
    ∃ u : D.ScalarH1, u.val.fst = coeffL2 D a (valL D i v) ∧
      ∀ j, u.val.snd j = productDeriv D a i j v := by
  let g : D.Derivs ℝ := WithLp.toLp 2 fun j => productDeriv D a i j v
  have hg : D.HasGrad (coeffL2 D a (valL D i v)) g := by
    intro j
    apply (deriv_ofL2_iff _ _ _).mp
    have he : High.deriv j (ofL2 D (valL D i v)) = ofL2 D (gradL D i j v) :=
      deriv_ofH1 j (column D i v)
    rw [← mul_ofL2,deriv_mul,he,mul_ofL2,mul_ofL2,← map_add]
    rfl
  exact ⟨⟨WithLp.toLp 2 (_,g),hg⟩,rfl,fun _ => rfl⟩

theorem coeff_inner (a : Coeff d) (u v : D.Bulk ℝ) :
    ⟪coeffL2 D a u,v⟫ = ⟪u,coeffL2 D a v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeffL2_ae a u,coeffL2_ae a v] with x hx hy
  rw [hx,hy,Real.inner_apply,Real.inner_apply]
  ring

theorem product_ibp [NeZero d] (a : Coeff d) (i j k : Fin d) (v z : D.VGraph) :
    ⟪valL D i z,productDeriv D a k j v⟫ = -⟪valL D k v,coeffL2 D a (gradL D i j z)⟫ := by
  obtain ⟨u,hu,hd⟩ := product_deriv D a k v
  have h := column_ibp D i j z u
  rw [hu,hd,coeff_inner,real_inner_comm (valL D i z)] at h
  exact eq_neg_of_add_eq_zero_right h

end NavierStokes.Linear
