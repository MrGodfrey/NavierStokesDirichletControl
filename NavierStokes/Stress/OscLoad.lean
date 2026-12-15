module

public import NavierStokes.Stress.LineMoments
public import NavierStokes.Spaces.HighWallTrace
public import NavierStokes.Potential.MotionNS
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

abbrev Field (d : ℕ) := ℝ → Point d → Point d

def Regular (f : Field d) := ContDiff ℝ ∞ (Function.uncurry f)

structure Load (D : Domain d) (I : Set ℝ) (f : Field d) : Prop where
  smooth : Regular f
  time : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, f t = 0
  wall : ∀ t, EqOn (f t) 0 (frontier D.carrier)

theorem spatial_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Point d → V} (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : SpaceTime d => fderiv ℝ (f z.1) z.2) := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have he : (fun z : SpaceTime d => fderiv ℝ (f z.1) z.2) =
      fun z => (fderiv ℝ (Function.uncurry f) z).comp L := by
    funext z
    have ha : HasFDerivAt (fun x : Point d => (z.1,x)) L z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (((h.differentiable (by simp) z).hasFDerivAt).comp z.2 ha).fderiv
  rw [he]
  exact (h.fderiv_right (by simp)).clm_comp contDiff_const

variable {U V : Field d} {x v : Point d}

theorem Regular.slice (h : Regular U) (t : ℝ) : ContDiff ℝ ∞ (U t) :=
  ContDiff.comp (g := Function.uncurry U) (f := fun x => (t,x)) (show ContDiff ℝ ∞ (Function.uncurry U) from h) (contDiff_const.prodMk contDiff_id)

def mixed (U V : Field d) (t : ℝ) (x : Point d) :=
  fderiv ℝ (U t) x (V t x) + fderiv ℝ (V t) x (U t x)

theorem Regular.mixed (h : Regular U) (k : Regular V) : Regular (Osc.mixed U V) :=
  ((spatial_smooth h).clm_apply k).add ((spatial_smooth k).clm_apply h)

theorem boundary_deriv {A : Point d → Point d} (hx : x ∈ frontier D.carrier)
    (hv : ⟪D.normal x,v⟫ = 0) (ha : DifferentiableAt ℝ A x)
    (he : EqOn A 0 (frontier D.carrier)) : fderiv ℝ A x v = 0 := by
  obtain ⟨γ,h0,hd,ht⟩ := Domain.wall_curve hx hv
  have ha' : HasFDerivAt A (fderiv ℝ A x) (γ 0) := h0.symm ▸ ha.hasFDerivAt
  exact ((ha'.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
    (show (fun _ => (0 : Point d)) =ᶠ[𝓝 0] A ∘ γ from ht.mono
      (fun _ h => (he h).symm))).unique (hasDerivAt_const _ _)

theorem mixed_load (w : Wave D I Q j) (h : Regular U)
    (he : ∀ t ∈ I, EqOn (U t) 0 (frontier D.carrier)) :
    Load D I (mixed U w.A) := by
  obtain ⟨K,hK,hs,hz⟩ := w.compact_time
  have hv (t : ℝ) (ht : t ∉ K) : mixed U w.A t = 0 := by
    funext x
    simp [mixed,hz t ht]
  refine ⟨h.mixed w.smooth,⟨K,hK,hs,hv⟩,?_⟩
  intro t x hx
  by_cases ht : t ∈ K
  · change mixed U w.A t x = 0
    rw [mixed,boundary_deriv hx (w.tangent t x hx)
      ((h.slice t).differentiable (by simp) x) (he t (hs ht)),
      show U t x = 0 from he t (hs ht) hx,map_zero,zero_add]
  exact congrFun (hv t ht) x

def paired (U V : Field d) (t : ℝ) := Domain.crossForce (U t) (V t)

theorem Regular.paired (h : Regular U) (k : Regular V) : Regular (Osc.paired U V) := by
  have hi : ContDiff ℝ ∞ (Function.uncurry (fun t x => ⟪U t x,V t x⟫)) :=
    ContDiff.inner ℝ (show ContDiff ℝ ∞ (Function.uncurry U) from h) k
  have hg := (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (spatial_smooth hi)
  exact ((show ContDiff ℝ ∞ (Function.uncurry (Osc.mixed V U)) from k.mixed h).sub hg).const_smul _

theorem Wave_symm (w : Wave D I Q j) {t : ℝ} (hx : x ∈ frontier D.carrier)
    (hq : Q ⊆ D.carrier) (u v : Point d) :
    ⟪fderiv ℝ (w.A t) x u,v⟫ = ⟪fderiv ℝ (w.A t) x v,u⟫ := by
  have hz : (t,x) ∉ tsupport w.H.val := fun h =>
    hx.2 (D.isOpen.interior_eq.symm ▸ hq (w.input.2 h).2)
  apply symmetric_gradient (atTime_smooth w.φ t).contDiffAt
  have hm := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
    (show ContinuousAt (fun y => (t,y)) x from continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hm] with y hy
  have he : atTime w.H t y = 0 := hy
  rw [w.field,he,zero_smul,add_zero]

theorem paired_load (w z : Wave D I Q j) (hq : Q ⊆ D.carrier) :
    Load D I (paired w.A z.A) := by
  obtain ⟨K,hK,hs,hz⟩ := w.compact_time
  have h : Regular w.A := w.smooth
  have k : Regular z.A := z.smooth
  refine ⟨h.paired k,⟨K,hK,hs,?_⟩,?_⟩
  · intro t ht
    funext x
    simp [paired,Domain.crossForce,hz t ht,gradient]
  intro t x hx
  exact crossForce_zero ((h.slice t).differentiable (by simp) x)
    ((k.slice t).differentiable (by simp) x) (Wave_symm w hx hq) (Wave_symm z hx hq)

end
end NavierStokes.Stress.Osc
