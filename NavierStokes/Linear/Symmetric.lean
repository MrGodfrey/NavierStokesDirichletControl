module

public import NavierStokes.Linear.Adjoint
public import NavierStokes.Products.Convection
public import NavierStokes.Stokes.NormalBody
public import NavierStokes.Stokes.NormalEquation

/-!
# Spatial Sobolev regularity of the adjoint transport

The symmetric gradient is contracted with a smooth space-time field.
In this lemma the velocity needs only a finite number of derivatives.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain Domain.High Strong Pressure

variable {d : ℕ} (D : Domain d) (B : Background d) (hd : d = 2 ∨ d = 3)
    {a b : ℝ} {w : ℝ → D.VGraph} {k : ℕ}

def sym (t : ℝ) (v : D.VGraph) : D.Velocity := B.backward D t v - D.massInclusion v

theorem sym_component (t : ℝ) (v : D.VGraph) (i : Fin d) :
    D.componentBulk i (B.sym D t v) = ∑ j,
      (coeffL2 D (B.col j t) (gradL D i j v) + coeffL2 D (B.col j t) (gradL D j i v)) := by
  rw [sym,map_sub,B.backward_component]
  exact add_sub_cancel_left _ _

theorem sym_ae (t : ℝ) (v : D.VGraph) :
    ∀ᵐ x ∂D.bulk, ∀ i, B.sym D t v x i = ∑ j,
      B.field (t,x) j * (v.val.snd j x i + v.val.snd i x j) := by
  apply ae_all_iff.mpr
  intro i
  let g := fun (r j l : Fin d) => coeffL2 D (B.col l t) (gradL D r j v)
  have hg (r j l) : ∀ᵐ x ∂D.bulk, g r j l x = B.field (t,x) l * v.val.snd j x r := by
    filter_upwards [coeffL2_ae (B.col l t) (gradL D r j v),gradL_ae D r j v] with x hx he
    rw [he] at hx
    exact hx
  have h := D.componentBulk_ae i (B.sym D t v)
  rw [B.sym_component] at h
  filter_upwards [h,Lp.coeFn_finsetSum Finset.univ (fun j => g i j j + g j i j),
    ae_all_iff.mpr (fun j => Lp.coeFn_add (g i j j) (g j i j)),
    ae_all_iff.mpr (fun j => hg i j j),ae_all_iff.mpr (fun j => hg j i j)]
    with x hx hsum ha hb hc
  rw [← hx,hsum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [ha j,Pi.add_apply,hb j,hc j,mul_add]

theorem product_component {j : Fin d}
    {F : D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1) →L[ℝ] D.vectorSobolev (k+1)}
    (hF : ∀ u v, ∀ᵐ x ∂D.bulk, D.vectorSobolevEmbed (k+1) (F u v) x =
      D.vectorSobolevEmbed (k+2) u x j • D.vectorSobolevEmbed (k+1) v x)
    (t : ℝ) (v : D.VGraph) (U : D.vectorSobolev (k+2))
    (hU : D.vectorSobolevEmbed (k+2) U = D.massInclusion v) (i r : Fin d) :
    D.sobolevEmbed (k+1)
      (F (bodySobolev D B.smooth (k+2) t) (D.vectorSobolevPartial (k+1) r U) i) =
      coeffL2 D (B.col j t) (gradL D i r v) := by
  have hg : D.HasGrad (D.vectorSobolevEmbed (k+2) U) v.val.snd := by
    rw [hU]
    exact D.VEmbed_hasGrad v
  let Y := bodySobolev D B.smooth (k+2) t
  let Z := D.vectorSobolevPartial (k+1) r U
  have hh := hF Y Z
  rw [show D.vectorSobolevEmbed (k+2) Y = _ from bodySobolev_apply D B.smooth (k+2) t,
    show D.vectorSobolevEmbed (k+1) Z = _ from D.vectorSobolevPartial_apply _ U hg r] at hh
  rw [← D.component_vectorSobolevEmbed]
  apply Lp.ext
  filter_upwards [D.componentBulk_ae i (D.vectorSobolevEmbed (k+1) (F Y Z)),hh,
    bodySlice_ae D B.smooth.continuous t,coeffL2_ae (B.col j t) (gradL D i r v),
    gradL_ae D i r v] with x hx hf hy hw he
  rw [hx,hf,hy,hw,he,PiLp.smul_apply,smul_eq_mul]
  rfl

include hd in
theorem sym_order (h : SmoothOrder D (k+2) (D.massInclusion ∘ w) (Ioo a b)) :
    SmoothOrder D (k+1) (fun t => B.sym D t (w t)) (Ioo a b) := by
  obtain ⟨U,hU,he⟩ := h
  choose F hF using D.exists_highFlux hd k
  let G := fun j r t => F j (bodySobolev D B.smooth (k+2) t) (D.vectorSobolevPartial (k+1) r (U t))
  have hG (j r) : ContDiffOn ℝ ∞ (G j r) (Ioo a b) :=
    ((F j).contDiff.comp (bodySobolev_smooth D B.smooth (k+2))).contDiffOn.clm_apply
      ((D.vectorSobolevPartial (k+1) r).contDiff.comp_contDiffOn hU)
  let V : ℝ → D.vectorSobolev (k+1) := fun t i => ∑ j, (G j j t i + G j i t j)
  refine ⟨V,contDiffOn_pi.mpr (fun i => ?_),fun t ht => D.velocity_ext (fun i => ?_)⟩
  · apply ContDiffOn.sum
    intro j _
    exact ((contDiffOn_pi.mp (hG j j)) i).add ((contDiffOn_pi.mp (hG j i)) j)
  · rw [D.component_vectorSobolevEmbed,B.sym_component]
    unfold V
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add]
    exact congrArg₂ (· + ·) (product_component D B (hF j) t _ _ (he t ht) i j)
      (product_component D B (hF j) t _ _ (he t ht) j i)

end NavierStokes.Linear.Background
