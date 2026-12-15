module

public import NavierStokes.Observability.AdjointSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Combining the elliptic and parabolic sources

The physical pressure has been eliminated except for the local
gradient of the shifted pressure and the regularity cost. The
coefficient on the first-order jet is independent of the time weight.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M L R : ℝ} {O : Domain d} {F : D.SpatialWeight O.carrier}
    {W : Set (Point d)}

/-- Terms that remain outside the heat estimate, before time integration. -/
def Slice.error (S : Slice D M) (O : Domain d) (W : Set (Point d)) (L r : ℝ) :=
  pW L r * (∫ x, ‖gradient S.shifted x‖^2 ∂O.bulk) +
  pQ L r * S.K + velocityObservation D W S.u

namespace SpatialBounds

variable {A₀ : SpatialBounds F}

/-- Coefficient for the first-order terms that will be absorbed. -/
def lowerOrder (A₀ : SpatialBounds F) (M : ℝ) :=
  8 * (d:ℝ)^3 * M^2 + 2*A₀.comparison * (9 * (d:ℝ)^4 * M^2)

private theorem sum_three {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    a*x + b*y + c*z ≤ (a+b+c)*(x+y+z) := by
  linarith only [mul_nonneg ha hy,mul_nonneg ha hz,mul_nonneg hb hx,
    mul_nonneg hb hz,mul_nonneg hc hx,mul_nonneg hc hy]

theorem WallJet.source [NeZero d] (H : A₀.WallJet L R) (M : ℝ)
    (ho : O.carrier ⊆ W) (hW : W ⊆ D.carrier) (hL : A₀.threshold ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 2^4+2^8 ≤ r → 2*R^3 ≤ r → ∀ S : Slice D M,
      S.heatMass F.f L r + 2*(A₀.m^2 * L^4) * S.localMassSum O F.f L r ≤
        A₀.lowerOrder M * S.jetMass F.f L r + C * S.error O W L r := by
  obtain ⟨c,hc,he⟩ := H.local_gradient (ho.trans hW) hL
  obtain ⟨b,hb,hw⟩ := Slice.wall_bound D M F.smooth
  let c₁ := 2*A₀.comparison*c
  let c₂ := 2*A₀.comparison*R^5*b
  let c₃ := 2*(A₀.m^2 * L^4)*bound L 3
  have hC := A₀.comparison_pos
  have hR := zero_lt_one.trans_le H.large
  have h₁ : 0 ≤ c₁ := by unfold c₁; positivity
  have h₂ : 0 ≤ c₂ := by unfold c₂; positivity
  have h₃ : 0 ≤ c₃ := by unfold c₃ bound; positivity
  refine ⟨c₁+c₂+c₃,by positivity,?_⟩
  intro r hr hr' S
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ := zero_le_one.trans hr₁
  have hi := he r hr hr' S.shifted S.shifted_smooth
  have hj := S.heat_integral F.smooth L r
  have hn : 0 ≤ ∫ x, pressSource F.f L r S.shifted x ∂D.bulk :=
    integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hp := (div_le_self hn hr₁).trans (S.press_integral F.smooth L r)
  have hq := mul_le_mul_of_nonneg_left (hw S)
    (show 0 ≤ R^5 * Real.exp (-2*A L r 0) / r^2 by positivity)
  have ht := mul_le_mul_of_nonneg_left (S.local_le F (A₀.threshold_large hL) hr₀ ho)
    (show 0 ≤ 2*(A₀.m^2 * L^4) by positivity)
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left
    (add_le_add_left hp (c * r^2 * Real.exp (-2*A L r 1) * (∫ x, ‖gradient S.shifted x‖^2 ∂O.bulk)))
    (R^5 * Real.exp (-2*A L r 0) / r^2 * wallError D F.f S.shifted)) hC.le
  have hv := mul_le_mul_of_nonneg_left hq hC.le
  have hd := sum_three h₁ h₂ h₃
    (show 0 ≤ pW L r * (∫ x, ‖gradient S.shifted x‖^2 ∂O.bulk)
      from mul_nonneg (by unfold pW; positivity) (integral_nonneg fun _ => sq_nonneg _))
    (show 0 ≤ pQ L r * S.K from mul_nonneg (by unfold pQ; positivity) S.pJet.nonneg)
    (velocityObservation_nonneg D W S.u)
  unfold lowerOrder Slice.error
  unfold c₁ c₂ c₃ pW pQ at hd ⊢
  simp only [div_eq_mul_inv] at hi hm hv hd ⊢
  linarith only [hi,hj,ht,hm,hv,hd]

end SpatialBounds

end NavierStokes.Observability.Heat
