module

public import NavierStokes.Products.Gradient
public import NavierStokes.Pressure.LiftGraph
public import NavierStokes.Remainder.SlowLoad

/-! # The symmetrized convection on H² × H¹ with arbitrary traces -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain ContinuousLinearMap

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

include hd in
theorem bounded_component (j : Fin d) :
    ∃ L : D.vectorSobolev 2 →L[ℝ] Lp ℝ ∞ D.bulk,
      ∀ u, ⇑(L u) =ᵐ[D.bulk] fun x => D.vectorSobolevEmbed 2 u x j := by
  let : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have ho : MemLp (fun _ : Point d => (1:ℝ)) 2 D.bulk := memLp_const _
  let O := ho.toLp _
  let mult := lsmul ℝ ℝ (E := ℝ)
  let J : Lp ℝ ∞ D.bulk →L[ℝ] D.Bulk ℝ := (mult.holderL D.bulk ∞ 2 2).flip O
  have hJ (v : Lp ℝ ∞ D.bulk) : ⇑(J v) =ᵐ[D.bulk] v := by
    filter_upwards [mult.coeFn_holder (r := 2) v O,ho.coeFn_toLp] with x hx he
    change J v x = v x * O x at hx
    rw [hx,show O x = 1 from he,mul_one]
  have hi : Function.Injective J := fun u v he => Lp.ext
    ((hJ u).symm.trans (by rw [he]; exact hJ v))
  let P := D.componentBulk j ∘L D.vectorSobolevEmbed 2
  have hr (u) : ∃ v, J v = P u := by
    have hm : MemLp (P u) ∞ D.bulk := (D.vectorSobolev_reg 2 u j).bounded hd
    exact ⟨hm.toLp _,Lp.ext ((hJ _).trans hm.coeFn_toLp)⟩
  obtain ⟨L,hL⟩ := High.closed_lift J hi P hr
  exact ⟨L,fun u => (hJ _).symm.trans (by rw [hL]; exact D.componentBulk_ae j _)⟩

def column (j : Fin d) : D.gradientGraph (Point d) →L[ℝ] D.Velocity :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Velocity) j) ∘L
    (WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))) ∘L (D.gradientGraph (Point d)).subtypeL

def advect : D.vectorSobolev 2 →L[ℝ] D.gradientGraph (Point d) →L[ℝ] D.Velocity :=
  ∑ j, ((lsmul ℝ ℝ (E := Point d)).holderL D.bulk ∞ 2 2).bilinearComp
    (bounded_component D hd j).choose (column D j)

def stretch : D.vectorSobolev 2 →L[ℝ] D.gradientGraph (Point d) →L[ℝ] D.Velocity :=
  ∑ j, (D.flux j).flip.bilinearComp
    (D.vectorSobolevFour 0 hd ∘L D.vectorSobolevPartial 1 j) (D.fourEmbed _ hd)

theorem advect_ae (u : D.vectorSobolev 2) (v : D.gradientGraph (Point d)) :
    ⇑(advect D hd u v) =ᵐ[D.bulk] fun x =>
      ∑ j, D.vectorSobolevEmbed 2 u x j • v.val.snd j x := by
  let L := fun j => (bounded_component D hd j).choose u
  let m := lsmul ℝ ℝ (E := Point d)
  let P := fun j => m.holderL D.bulk ∞ 2 2 (L j) (column D j v)
  have he : advect D hd u v = ∑ j, P j := by simp only [advect,_root_.sum_apply]; rfl
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ P,
    ae_all_iff.mpr (fun j => m.coeFn_holder (r := 2) (L j) (column D j v)),
    ae_all_iff.mpr (fun j => (bounded_component D hd j).choose_spec u)] with x hx hm hu
  rw [hx,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hu j]
  exact hm j

theorem stretch_ae (u : D.vectorSobolev 2) (v : D.gradientGraph (Point d))
    {g : D.Derivs (Point d)} (hg : D.HasGrad (D.vectorSobolevEmbed 2 u) g) :
    ⇑(stretch D hd u v) =ᵐ[D.bulk] fun x =>
      ∑ j, v.val.fst x j • g j x := by
  let L := fun j => D.vectorSobolevFour 0 hd (D.vectorSobolevPartial 1 j u)
  let V := D.fourEmbed _ hd v
  let P := fun j => D.flux j V (L j)
  have he : stretch D hd u v = ∑ j, P j := by simp only [stretch,_root_.sum_apply]; rfl
  have hL (j) : ⇑(L j) =ᵐ[D.bulk] g j := by
    rw [← D.vectorSobolevPartial_apply 1 u hg j]
    exact D.vectorSobolevFour_ae ..
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ P,
    ae_all_iff.mpr (fun j => D.flux_ae j V (L j)),
    ae_all_iff.mpr hL,fourEmbed_ae hd v] with x hx hm hu hv
  rw [hx,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hv,← hu j]
  exact hm j


def interaction : D.vectorSobolev 2 →L[ℝ] D.VGraph →L[ℝ] D.Velocity :=
  (advect D hd + stretch D hd).bilinearComp (ContinuousLinearMap.id ℝ _) D.toH1Graph

theorem represents {W : Point d → Point d} (u : D.gradientGraph (Point d))
    (hW : ContDiff ℝ ∞ W) (hu : ⇑u.val.fst =ᵐ[D.bulk] W) :
    D.Represents u.val W := by
  have hm (i : Fin d) := D.continuous_mem_bulk
    ((hW.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))
  let g : D.Derivs (Point d) := WithLp.toLp 2 fun i => (hm i).toLp _
  have h : D.Represents (WithLp.toLp 2 (u.val.fst,g)) W :=
    ⟨hW,hu,fun i => (hm i).coeFn_toLp⟩
  have hg : u.val.snd = g := u.property.unique h.hasGrad
  exact ⟨hW,hu,by rw [hg]; exact h.2.2⟩

variable [NeZero d]

theorem forward_eq {G : Background d} {t : ℝ}
    (hs : D.SmoothSolenoidal (G.slice t)) (u : D.vectorSobolev 2)
    (hu : ⇑(D.vectorSobolevEmbed 2 u) =ᵐ[D.bulk] G.slice t) :
    G.forward D t = D.VEmbed - interaction D hd u := by
  have hr : D.Represents (D.vectorSobolevJet 1 u).val (G.slice t) := by
    apply represents D _ (G.slice_smooth t)
    rw [D.vectorSobolevJet_apply]
    exact hu
  ext1 v
  apply Lp.ext
  let A := advect D hd u (D.toH1Graph v)
  let S := stretch D hd u (D.toH1Graph v)
  change ⇑(G.forward D t v) =ᵐ[D.bulk] ⇑(D.VEmbed v - (A+S))
  filter_upwards [G.forward_vector hs v,advect_ae D hd u (D.toH1Graph v),
    stretch_ae D hd u (D.toH1Graph v) (D.vectorSobolevJet_grad 1 u),
    Lp.coeFn_sub (D.VEmbed v) (A+S),Lp.coeFn_add A S,hu,
    ae_all_iff.mpr hr.2.2] with x hx ha hs' hsub hadd he hd'
  rw [hx,hsub,Pi.sub_apply,hadd,Pi.add_apply]
  change A x = _ at ha
  change S x = _ at hs'
  rw [ha,hs',he,D.toH1Graph_val,← sub_sub]
  congr 1
  conv_lhs => rw [← sum_axis (D.VEmbed v x),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hd',map_smul];rfl

end NavierStokes.Linear.Boundary.Entry
