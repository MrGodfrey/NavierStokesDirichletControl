module

public import NavierStokes.NormalWave.Poisson
import Mathlib.Tactic.Ring

/-!
# Real components and spatial jets of a complex potential

The real and imaginary components are taken by bounded real-linear
maps and differentiation in the spatial coordinates commutes with them.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain

variable {D : Domain d} {x : Point d} {t : ℝ} {u : Scalar d}
  {v : SpaceTime d → ℝ} {z : SpaceTime d} {k : ℕ} {B : ℝ}

def sectionAt {E : Type*} (v : SpaceTime d → E) (t : ℝ) (x : Point d) := v (t,x)

theorem section_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : SpaceTime d → E} (h : ContDiff ℝ ∞ v) (t : ℝ) :
    ContDiff ℝ ∞ (sectionAt v t) := h.comp (contDiff_const.prodMk contDiff_id)

theorem grad_component (v : Point d → ℝ) (x : Point d) (i : Fin d) :
    gradient v x i = fderiv ℝ v x (axis i) := by
  rw [← axes,inner_gradient_left]

theorem part_map (f : Scalar d) (h : ContDiff ℝ ∞ f) (i : Fin d) (x : Point d)
    (L : ℂ →L[ℝ] ℝ) : fderiv ℝ (L ∘ f) x (axis i) = L (part i f x) := by
  rw [fderiv_comp _ L.differentiableAt (h.differentiable (by simp) _),L.fderiv]
  rfl

theorem grad_map (h : ContDiff ℝ ∞ u) (i : Fin d) (x : Point d) (L : ℂ →L[ℝ] ℝ) :
    gradient (L ∘ u) x i = L (part i u x) := by
  rw [grad_component,part_map _ h]

theorem lap_map (h : ContDiff ℝ ∞ u) (x : Point d) (L : ℂ →L[ℝ] ℝ) :
    scalarLap (L ∘ u) x = L (lap u x) := by
  rw [scalarLap,Piola.div_coords ((grad_smooth (L.contDiff.comp h)).differentiable
    (by simp) _),lap,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (fun z => gradient (L ∘ u) z i) = L ∘ part i u :=
    funext fun y => grad_map h i y L
  rw [he,part_map _ (contDiff_iff_contDiffAt.mpr fun _ => part_smooth h.contDiffAt i)]

def spatial (i : Fin d) (v : SpaceTime d → ℝ) (z : SpaceTime d) :=
  fderiv ℝ v z (0,axis i)

theorem spatial_smooth (h : ContDiff ℝ ∞ v) (i : Fin d) :
    ContDiff ℝ ∞ (spatial i v) := (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem spatial_jet (h : ContDiff ℝ ∞ v) (hb : JetBound (k+1) v z B) (i : Fin d) :
    JetBound k (spatial i v) z B :=
  jet_part h.contDiffAt (v := (0,axis i)) (by simp [Prod.norm_def,axis]) hb

theorem spatial_eq (h : ContDiff ℝ ∞ v) (t : ℝ) (x : Point d) (i : Fin d) :
    spatial i v (t,x) = gradient (sectionAt v t) x i := by
  have he : HasFDerivAt (fun y => (t,y)) (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have ht := (h.differentiable (by simp) (t,x)).hasFDerivAt.comp x he
  rw [grad_component]
  exact (DFunLike.congr_fun ht.fderiv (axis i)).symm

theorem spatial_support (v : SpaceTime d → ℝ) (i : Fin d) :
    tsupport (spatial i v) ⊆ tsupport v := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra he
  exact hz (by simp [spatial,(notMem_tsupport_iff_eventuallyEq.mp he).fderiv_eq])

theorem spatial_zero (h : ContDiff ℝ ∞ v) (hz : ∀ y, v (t,y) = 0) (x : Point d) (i : Fin d) :
    spatial i v (t,x) = 0 := by
  rw [spatial_eq h,grad_component,show sectionAt v t = 0 from funext hz]
  simp

end NavierStokes.NormalWave
