module

public import NavierStokes.Remainder.RapidDrive
public import NavierStokes.Remainder.RapidFamily
public import NavierStokes.Remainder.SlowFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From wall-layer approximations of slow trajectories to arbitrarily short steering -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Domain

open Remainder Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


theorem BuildsLayers.short_drive [NeZero d] (hl : D.BuildsLayers)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hc : Realizes D hd N)
    {Q : Set (Point d)} (hQ : D.IsInteriorControl Q) : D.ShortDrive N Q := by
  intro x hx y T hT η hη
  obtain ⟨κ,hκ,hr⟩ := rapid_drive hn ha hc
  obtain ⟨κ',hk,h⟩ := hl κ hκ
  obtain ⟨B,hB,hsub,ε,he,hslow⟩ := slowFlow hd hn ha hx hQ y hT (half_pos hη)
  obtain ⟨S,hs,z,hz,hend⟩ := hslow κ' hk
  obtain ⟨s,ht,M,hM,hlay⟩ := h hB hsub hQ he.1 S hs hend
  obtain ⟨ρ,hρ,hdrive⟩ := hr ht.1 ht.2 M hM (η/2) (half_pos hη)
  have hsg : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ ρ := Ioc_mem_nhdsGT hρ
  obtain ⟨δ,⟨U,p,F,L,hf,hcpt,hsupp,hL,hU,hp,hdiv,hw,heq,hR,htail,hx',hy⟩,hδ,hδ'⟩ :=
    (hlay.and hsg).exists
  obtain ⟨u,e,l,hu,hu'⟩ := hdrive (U := U) (p := p) hf.continuous hL hδ hδ'
    hU hp hdiv hw heq hR htail hx' hy
  refine ⟨ε,he.1,he.2,u ε,⟨F,hf,hcpt,hsupp,u,e,l,hu,rfl⟩,?_⟩
  refine (dist_triangle (u ε) (y+z) y).trans_lt ?_
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left]
  linarith only [hu',hz]

end NavierStokes.Domain
