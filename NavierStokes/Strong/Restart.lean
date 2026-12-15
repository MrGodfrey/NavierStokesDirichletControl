module

public import NavierStokes.Strong.Physical
public import NavierStokes.Strong.Elliptic
public import NavierStokes.Strong.Saddle
public import NavierStokes.Stokes.TransportRegularity
import Mathlib.Tactic.Abel

/-! # Unconditional regular time intervals for the prescribed free solution -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff

variable {n : ℕ} {D : Domain n}

variable [NeZero n] {a b s t : ℝ} {u : D.Path}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity} {w : ℝ → D.VGraph}

theorem stokesH2 (D : Domain n) : StokesH2 D :=
  StokesH2.of_saddle fun f => (D.stokesSolve_h2 f).1

/-- The data needed to bootstrap spatial regularity. The load is the
unprojected force in the stationary Stokes equation at each time. -/
structure SmoothLoad (D : Domain n) [NeZero n] (u : D.Path) (a b : ℝ)
    (f : ℝ → D.Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Ioo a b)
  velocity : ∀ t ∈ Ioo a b, (D.stokesSolve (f t)).1.val.fst = u t
  equation : ∀ t ∈ Ioo a b, ∀ᵐ x ∂D.bulk,
    (-deriv u t - f t) x = ∑ j, u t x j • (D.stokesSolve (f t)).1.val.snd j x

theorem Regular.load (h : Regular D N u a b w) (hab : a ≤ b)
    (hr : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N) :
    ∃ f, SmoothLoad D u a b f := by
  obtain ⟨d,g,hs⟩ := h.strong
  obtain ⟨G,hG,_,he⟩ := hs.smooth_elliptic hr hab h.smooth
  let f := fun t => G t - D.VEmbed (w t)
  have hv (t) (ht : t ∈ Ioo a b) : (D.stokesSolve (f t)).1 = D.vToDirichlet (w t) := by
    have hh := shifted_load D (G t)
    rw [show D.VAdjoint (G t) = w t from (he t ht).1] at hh
    exact hh
  refine ⟨f,hG.sub (D.VEmbed.contDiff.comp_contDiffOn h.smooth),?_,?_⟩
  · intro t ht
    rw [hv t ht]
    exact (h.matches_path (Ioo_subset_Icc_self ht)).symm
  · intro t ht
    have hd := (h.matches_path.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)).deriv_eq
    have hh : -deriv u t - f t = N (w t) (G t) := by
      rw [hd]
      unfold f
      conv_lhs => rhs; lhs; rw [(he t ht).2]
      abel
    have hg : D.VAdjoint (G t) = w t := (he t ht).1
    have hu : u t = D.VEmbed (w t) := h.matches_path (Ioo_subset_Icc_self ht)
    rw [hh,hu,hv t ht]
    have hf := ha (w t) (G t)
    rw [hg] at hf
    exact hf

theorem free_regular (hd : n = 2 ∨ n = 3) (hu : D.Free u a b)
    (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ r q : ℝ, s < r ∧ r < q ∧ q < t ∧ D.Free u r b ∧
      (∃ w : ℝ → D.VGraph, ContDiffOn ℝ ∞ w (Ioo r q) ∧
        EqOn u (fun y => D.VEmbed (w y)) (Icc r q)) ∧
      ∃ f, SmoothLoad D u r q f := by
  obtain ⟨N,hr,hn,r,q,hs,hrq,hqt,hfree,w,hw⟩ := (stokesH2 D).regular hd hu ha hst hb
  exact ⟨r,q,hs,hrq,hqt,hfree,⟨w,hw.smooth,hw.matches_path⟩,hw.load hrq.le hr hn⟩

end NavierStokes.Strong
