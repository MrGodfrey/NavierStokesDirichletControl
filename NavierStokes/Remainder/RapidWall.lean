module

public import NavierStokes.Remainder.WallMomentum
public import NavierStokes.Remainder.RapidCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer from a smooth normal-wall approximation to an exact weak trajectory -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

theorem wall_balance {L : NavierStokes.Force d} (hr : Continuous L)
    {U : ℝ → Point d → Point d} {p : ℝ → Point d → ℝ}
    (hU : ContDiff ℝ ∞ (Function.uncurry U)) (hp : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t))
    (hu : ∀ t ∈ Icc a b, ∀ z ∈ D.carrier, Piola.div (U t) z = 0)
    (he : ∀ t ∈ Icc a b, ∀ z ∈ D.carrier, D.pointNS U p t z = L (t,z)) :
    SmoothBalance D ⟨Function.uncurry U,hU⟩ p (bodySlice D hr) a b := by
  refine ⟨hp,fun t ht => SmoothSolenoidal.of_piola
    ((hU.comp (contDiff_const.prodMk contDiff_id)).contDiffOn) (hu t ht),
    bodySlice_continuous D hr,fun t ht => ?_⟩
  refine (bodySlice_ae D hr t).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  exact (he t ht y hy).symm

set_option maxHeartbeats 650000 in
theorem rapid_wall [NeZero d]
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (hc : Realizes D hd N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {a b s : ℝ}, a ≤ s → s < b →
    ∀ M : ℝ, 0 ≤ M → ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {δ : ℝ} {U : ℝ → Point d → Point d} {p : ℝ → Point d → ℝ}
      {L : NavierStokes.Force d} {g : SpaceTime d → ℝ} {Γ Γ₀ : Set (Point d)}
      {x : D.Velocity} (hr : Continuous L), 0 < δ → δ ≤ ρ →
      ContDiff ℝ ∞ (Function.uncurry U) → (∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t)) →
      (∀ t ∈ Icc a b, ∀ z ∈ D.carrier, Piola.div (U t) z = 0) →
      (∀ t ∈ Icc a b, ∀ z ∈ D.carrier, D.pointNS U p t z = L (t,z)) →
      Rapid D U hr a b δ M κ →
      (∀ t ∈ Ioo s b, ∀ z ∈ D.carrier, L (t,z) = 0 ∧ ‖U t z‖ ≤ M ∧
        D.wallDist z * ‖fderiv ℝ (U t) z‖ ≤ M) →
      ContDiff ℝ ∞ g → HasCompactSupport g → D.wallSupport g ⊆ Ioo a b ×ˢ Γ₀ →
      Γ₀ ⊆ Γ → (∀ t ∈ Icc a b, ∀ z ∈ frontier D.carrier, U t z = g (t,z) • D.normal z) →
      (⇑x =ᵐ[D.bulk] U a) →
      ∃ c : ℝ → D.Wall ℝ, ∃ u : D.Path, D.SmoothBoundaryControl Γ₀ a b c ∧
        D.NormalControlled Γ x c u a b ∧
        ∃ z : D.VGraph, ‖z‖ < η ∧ ⇑(u b - D.VEmbed z) =ᵐ[D.bulk] U b := by
  obtain ⟨κ,hκ,h⟩ := rapid_correction hn hc
  refine ⟨κ,hκ,?_⟩
  intro a b s has hsb M hM η hη
  obtain ⟨ρ,hρ,hsol⟩ := h has hsb M hM η hη
  refine ⟨ρ,hρ,?_⟩
  intro δ U p L g Γ Γ₀ x hr hδ hle hU hp hdiv he hR htail hg hcg hsg hΓ hw hx
  let G : Background d := ⟨Function.uncurry U,hU⟩
  have hs : SmoothBalance D G p (bodySlice D hr) a b := wall_balance hr hU hp hdiv he
  obtain ⟨w,r,q,he',h'⟩ := hsol (G := G) hr hδ hle hs.solenoidal hR htail
  obtain ⟨c,hc',hec⟩ := Evolution.normal (G := G) he' hs hc (has.trans hsb.le)
    hg.continuous (hsg.trans (prod_mono (Subset.refl _) hΓ)) hw
  have hi : bodySlice D G.smooth.continuous a = x :=
    Lp.ext ((bodySlice_ae D G.smooth.continuous a).trans hx.symm)
  rw [map_zero,add_zero,hi] at hc'
  refine ⟨c,totalVelocity D G w,⟨g,hg,hcg,hsg,hec⟩,hc',w b,h',?_⟩
  rw [totalVelocity,Pi.add_apply,Function.comp_apply,add_sub_cancel_right]
  exact bodySlice_ae D G.smooth.continuous b

end NavierStokes.Remainder
