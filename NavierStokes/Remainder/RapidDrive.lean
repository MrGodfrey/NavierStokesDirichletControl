module

public import NavierStokes.Remainder.RapidCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rapidly oscillating vector forces with prescribed support and endpoint error -/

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

set_option maxHeartbeats 600000 in
theorem rapid_drive [NeZero d]
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hc : Realizes D hd N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {a b s : ℝ}, a ≤ s → s < b →
    ∀ M : ℝ, 0 ≤ M → ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {δ : ℝ} {U : ℝ → Point d → Point d} {p : ℝ → Point d → ℝ}
      {F L : NavierStokes.Force d} {x y : D.VGraph} (hf : Continuous F) (hr : Continuous L),
      0 < δ → δ ≤ ρ →
      ContDiff ℝ ∞ (Function.uncurry U) → (∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t)) →
      (∀ t ∈ Icc a b, ∀ z ∈ D.carrier, Piola.div (U t) z = 0) →
      (∀ t ∈ Icc a b, ∀ z ∈ frontier D.carrier, U t z = 0) →
      (∀ t ∈ Icc a b, ∀ z ∈ D.carrier, D.pointNS U p t z = F (t,z) + L (t,z)) →
      Rapid D U hr a b δ M κ →
      (∀ t ∈ Ioo s b, ∀ z ∈ D.carrier, L (t,z) = 0 ∧ ‖U t z‖ ≤ M ∧
        D.wallDist z * ‖fderiv ℝ (U t) z‖ ≤ M) →
      (⇑(D.VEmbed x) =ᵐ[D.bulk] U a) → (⇑(D.VEmbed y) =ᵐ[D.bulk] U b) →
      ∃ u e l, Strong.Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N a b x
        (bodySlice D hf) u e l ∧ ‖u b - y‖ < η := by
  obtain ⟨κ,hκ,h⟩ := rapid_correction hn hc
  refine ⟨κ,hκ,?_⟩
  intro a b s has hsb M hM η hη
  obtain ⟨ρ,hρ,hsol⟩ := h has hsb M hM η hη
  refine ⟨ρ,hρ,?_⟩
  intro δ U p F L x y hf hr hδ hle hU hp hdiv hw he hR htail hx hy
  let G : Background d := ⟨Function.uncurry U,hU⟩
  have hs : SmoothBalance D G p (bodySlice D hf + bodySlice D hr) a b :=
    smooth_balance hU hp hf hr hdiv he
  obtain ⟨w,r,g,he',h'⟩ := hsol (G := G) hr hδ hle hs.solenoidal hR htail
  obtain ⟨u,e,l,hu,hb'⟩ := hs.correct (fun t ht z hm => hw t ht z hm) ha
    (has.trans hsb.le) hx hy he'
  refine ⟨u,e,l,hu,?_⟩
  rwa [hb',add_sub_cancel_left]

end NavierStokes.Remainder
