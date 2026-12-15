module

public import NavierStokes.Observability.HeatBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Positive mass and gradient terms in the Carleman estimate

The shifted multiplier gives gradient coercivity everywhere. On the
observation region the mass coefficient can have the opposite sign.
Moving it to the right costs at most twice the target mass there.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W} {l s t L : ℝ}

namespace SpatialBounds

variable (B : SpatialBounds F)

theorem coefficient_lower (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l)
    {x : Point d} (hx : x ∈ closure D.carrier) :
    let a := phase F.f L s l
    let V := potential a
    let w := weight F.f L s l t x
    let g := dot F.f F.f x
    (2 * g^2 - B.m^2) * L^4 * w^3 ≤
      massCoeff (a t) (V t) (shifted F.f B.δ L s l t) (dt V t) x := by
  have h₀ := B.threshold_large hL
  have h₁ : 1 ≤ L := by linarith
  have hη : F.f x ∈ Icc 0 1 := ⟨F.toDefining.nonneg hx,F.upper _ hx⟩
  have hX : L ≤ weight F.f L s l t x := X_large h₀ hη hs ht
  obtain ⟨hb,he,hf⟩ := weighted_time_bounds h₀ hη hs ht
  have H := B.bounds x hx
  have hG := (le_abs_self _).trans H.slope
  have hr := (abs_le.mp (remainder_le h₁ hX B.large H.slope H.lap H.cross H.slopeLap hb he hf)).1
  have hV := potential_lower F.smooth h₀ hs ht B.large hη hG
  have hδ := shift_error h₁ hX B.large (Ioc_subset_Icc_self B.δ_mem) hG H.lap hV
  have hl := zero_le_one.trans h₁
  have hw := hl.trans hX
  have hm := mul_le_mul_of_nonneg_right (B.threshold_mass hL)
    (show 0 ≤ L^3 * weight F.f L s l t x ^3 by positivity)
  dsimp only
  rw [massCoeff_shift F.smooth B.δ L s ht,massCoeff_eq F.smooth L s ht]
  linarith only [hr,hδ,hm]

theorem gradient_lower (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l)
    {x : Point d} (hx : x ∈ closure D.carrier) (z : Point d) :
    let a := phase F.f L s l t
    let h := shifted F.f B.δ L s l t
    B.δ * L^2 * weight F.f L s l t x * ‖z‖^2 ≤
      -4 * hess a x z z + 2 * (h x + lap a x) * ‖z‖^2 := by
  have h₀ := B.threshold_large hL
  have hl : 0 ≤ L := by linarith
  have hη : F.f x ∈ Icc 0 1 := ⟨F.toDefining.nonneg hx,F.upper _ hx⟩
  have hw : 0 ≤ weight F.f L s l t x := hl.trans (X_large h₀ hη hs ht)
  have H := B.bounds x hx
  have hk := (le_abs_self _).trans H.lap
  have hh := (abs_le.mp (H.hess z)).1
  have h₁ := mul_le_mul_of_nonneg_right (B.threshold_shift hL)
    (show 0 ≤ L * weight F.f L s l t x * ‖z‖^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ L * weight F.f L s l t x * ‖z‖^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ L * weight F.f L s l t x by positivity)
  have h₄ : 0 ≤ L^2 * weight F.f L s l t x * ⟪gradient F.f x,z⟫^2 := by positivity
  have h₅ : 0 ≤ L^2 * weight F.f L s l t x * dot F.f F.f x * ‖z‖^2 := by
    rw [dot_self]
    positivity
  dsimp only
  rw [phase_hess F.smooth,phase_lap F.smooth,shifted,adjust]
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Carleman mass at a spatial point with already conjugated unknown. -/
def scaledMass (u : Point d → ℝ) (L s l t : ℝ) (x : Point d) :=
  B.m^2 * L^4 * weight F.f L s l t x ^ 3 * u x ^ 2

/-- The two derivative squares and the positive mass and gradient terms. -/
def target (u T : Point d → ℝ) (L s l t : ℝ) (x : Point d) :=
  let a := phase F.f L s l
  B.scaledMass u L s l t x +
  B.δ * L^2 * weight F.f L s l t x * ‖gradient u x‖ ^ 2 +
  (plus u (potential a t) x ^ 2 + minus u T (a t) x ^ 2) / 2

theorem lower (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l)
    (u T : Point d → ℝ) {x : Point d} (hx : x ∈ closure D.carrier) :
    let a := phase F.f L s l
    let V := potential a
    B.target u T L s l t x ≤
      gain u T (a t) (V t) (shifted F.f B.δ L s l t) (dt V t) x +
      2 * W.indicator (B.scaledMass u L s l t) x := by
  have hG := B.gradient_lower hL hs ht hx (gradient u x)
  have hM := mul_le_mul_of_nonneg_right (B.coefficient_lower hL hs ht hx) (sq_nonneg (u x))
  have h₀ := B.threshold_large hL
  have hη : F.f x ∈ Icc 0 1 := ⟨F.toDefining.nonneg hx,F.upper _ hx⟩
  have hw : 0 ≤ weight F.f L s l t x :=
    (show 0 ≤ L by linarith).trans (X_large h₀ hη hs ht)
  have he : B.scaledMass u L s l t x ≤
      (2 * (dot F.f F.f x)^2 - B.m^2) * L^4 * weight F.f L s l t x ^ 3 * (u x)^2 +
        2 * W.indicator (B.scaledMass u L s l t) x := by
    by_cases hw' : x ∈ W
    · rw [indicator_of_mem hw',scaledMass]
      have hh : 0 ≤ (dot F.f F.f x)^2 * L^4 * weight F.f L s l t x ^ 3 * u x ^ 2 :=
        by positivity
      linarith only [hh]
    rw [indicator_of_notMem hw',mul_zero,add_zero,scaledMass]
    have hm := pow_le_pow_left₀ B.small.1.le (B.away x ⟨hx,hw'⟩) 2
    gcongr
    linarith only [hm]
  dsimp only [target,gain,bulk] at *
  rw [dot_self u]
  unfold massCoeff at hM
  linarith only [hG,hM,he]

end SpatialBounds

end NavierStokes.Observability.Heat
