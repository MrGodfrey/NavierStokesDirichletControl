module

public import NavierStokes.BoundaryDirection.LinearCounter
import Mathlib.Tactic.Ring

/-!
# Identification of the symmetric flux in the gradient graph

Each derivative has a classical representative. Both orders in the flux are taken before summing over the physical coordinates.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

open Domain.High Stress

theorem lapV_eq (A : Background d) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    lapV A.field (t,x) = D.vectorLaplace (A.slice t) x := by
  rw [D.vectorLaplace_eq _ hx]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialV_eq (partialV_smooth A.smooth j)]
  have he : sectionAt (partialV j A.field) t =
      fun y => fderiv ℝ (A.slice t) y (axis j) :=
    funext fun y => partialV_eq A.smooth t y j
  rw [he]

theorem partialV_flux (B A : Background d) (t : ℝ) (x : Point d) (j i : Fin d) :
    partialV j (fluxV B.field A.field j) (t,x) i =
      B.slice t x j * fderiv ℝ (A.slice t) x (axis j) i +
        fderiv ℝ (B.slice t) x (axis j) j * A.slice t x i := by
  rw [partialV_eq (fluxV_smooth B.smooth A.smooth j)]
  have hc : DifferentiableAt ℝ (fun y => B.slice t y j) x :=
    (contDiff_euclidean.mp (B.slice_smooth t) j).differentiable (by simp) _
  change fderiv ℝ ((fun y => B.slice t y j) • A.slice t) x (axis j) i = _
  rw [fderiv_smul hc ((A.slice_smooth t).differentiable (by simp) x)]
  simp [ContinuousLinearMap.smulRight_apply,axis_component_deriv
    ((B.slice_smooth t).differentiable (by simp) x),NormalWave.axes]

theorem columnProduct_ae (D : Domain d) (B A : Background d) (t : ℝ) (l i j : Fin d) :
    ∀ᵐ x ∂D.bulk, columnProduct D (B.col l t) i j (bodyJet D A t).val x =
      B.slice t x l * fderiv ℝ (A.slice t) x (axis j) i +
        fderiv ℝ (B.slice t) x (axis j) l * A.slice t x i := by
  let a := B.col l t
  let b := Smooth.D (axis j) a
  let u := (bodyJet D A t).val
  let p := D.componentBulk i (u.snd j)
  let q := D.componentBulk i u.fst
  have h := bodyJet_rep D A t
  filter_upwards [coeffL2_ae a p,coeffL2_ae b q,D.componentBulk_ae i (u.snd j),
    D.componentBulk_ae i u.fst,h.2.1,h.2.2 j,Lp.coeFn_add (coeffL2 D a p) (coeffL2 D b q)]
    with x ha hb hp hq hv hg hs
  have he : b.val x = (fderiv ℝ (B.slice t) x (axis j)) l := by
    change fderiv ℝ (fun y => B.slice t y l) x (axis j) = _
    rw [axis_component_deriv ((B.slice_smooth t).differentiable (by simp) x),NormalWave.axes]
  change (coeffL2 D a p + coeffL2 D b q) x = _
  rw [hs,Pi.add_apply,ha,hb,he]
  unfold p q
  rw [hp,hq]
  unfold u
  rw [hv,hg]
  rfl

theorem transport_ae (D : Domain d) (B A : Background d) (t : ℝ) :
    ⇑(Linear.Boundary.transport D B t (bodyJet D A t).val) =ᵐ[D.bulk] fun x =>
      convV B.field A.field (t,x) + convV A.field B.field (t,x) := by
  let P := fun l i j => columnProduct D (B.col l t) i j (bodyJet D A t).val
  suffices ∀ i : Fin d, ∀ᵐ x ∂D.bulk, Linear.Boundary.transport D B t (bodyJet D A t).val x i =
      convV B.field A.field (t,x) i + convV A.field B.field (t,x) i by
    filter_upwards [ae_all_iff.mpr this] with x hx
    exact PiLp.ext hx
  intro i
  have he := D.componentBulk_ae i (Linear.Boundary.transport D B t (bodyJet D A t).val)
  rw [transport_component] at he
  filter_upwards [he,Lp.coeFn_finsetSum Finset.univ (fun j => P j i j + P i j j),
    ae_all_iff.mpr (fun j => Lp.coeFn_add (P j i j) (P i j j)),
    ae_all_iff.mpr (fun j => columnProduct_ae D B A t j i j),
    ae_all_iff.mpr (fun j => columnProduct_ae D B A t i j j)] with x hx hsum hp he hf
  let e := EuclideanSpace.proj (𝕜 := ℝ) i
  rw [← hx]
  change (∑ j, (P j i j + P i j j)) x = e (convV B.field A.field (t,x)) +
    e (convV A.field B.field (t,x))
  rw [hsum,Finset.sum_apply,convV,convV,map_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hp,Pi.add_apply]
  change P j i j x + P i j j x = partialV j (fluxV B.field A.field j) (t,x) i +
    partialV j (fluxV A.field B.field j) (t,x) i
  unfold P
  rw [he,hf,partialV_flux,partialV_flux]
  ring

end NavierStokes.BoundaryDirection
