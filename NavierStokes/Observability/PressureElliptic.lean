module

public import NavierStokes.Observability.PressureFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Elliptic Carleman estimate for pressure with no prescribed trace

The differentiated pressure in the bulk is estimated by the weighted
Laplacian, a local zeroth-order term, and an unweighted wall norm of
order two with coefficient exp(−2 A₀)/r².
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W} {p η : Point d → ℝ}
    {L r M : ℝ}

theorem pressGrad_continuous (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) (L r : ℝ) :
    Continuous (pressGrad η L r p) := by
  have h₁ := hη.continuous
  have h₂ := (grad_smooth hp).continuous
  unfold pressGrad A β
  fun_prop

theorem pressSource_continuous (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) (L r : ℝ) :
    Continuous (pressSource η L r p) := by
  have h₁ := hη.continuous
  have h₂ := (lap_smooth hp).continuous
  unfold pressSource A β
  fun_prop

theorem pressMass_continuous (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) (L r : ℝ) :
    Continuous (pressMass η L r p) := by
  have h₁ := hη.continuous
  have h₂ := hp.continuous
  unfold pressMass massWeight X A β
  fun_prop

theorem pressMass_le (hL : 8 ≤ L) (hr : 0 ≤ r) {x : Point d} (hx : η x ∈ Icc 0 1)
    (p : Point d → ℝ) :
    pressMass η L r p x ≤
      Real.exp (-2*A L r 1) * (r * Real.exp (9*L))^3 * p x ^ 2 := by
  have hb : β L (η x) ≤ β L 1 := by rw [β_one]; exact (β_bounds hL hx).2
  have ha : A L r 1 ≤ A L r (η x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hr
  have hw := X_bounds hL hr hx
  have hw₀ := hr.trans hw.1
  unfold pressMass massWeight
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (Real.exp_le_exp.mpr (by linarith)) (pow_le_pow_left₀ hw₀ hw.2 3)
    (pow_nonneg hw₀ 3) (Real.exp_pos _).le) (sq_nonneg _)

namespace SpatialBounds

variable {B : SpatialBounds F}

theorem frozen_integral (hW : MeasurableSet W) (hL : B.threshold ≤ L) (hr : 2^4+2^8 ≤ r)
    (hp : ContDiff ℝ ∞ p) :
    r * (∫ x, pressGrad F.f L r p x ∂D.bulk) +
      B.comparison * (∫ x, div (frozenFlux F.f B.δ L r p) x ∂D.bulk) ≤
    B.comparison * ((∫ x, pressSource F.f L r p x ∂D.bulk) +
      2 * (B.m^2 * L^4) * (∫ x in W, pressMass F.f L r p x ∂D.bulk)) := by
  have hi := integrable_bulk D (pressGrad_continuous F.smooth hp L r)
  have hj := integrable_bulk D (div_smooth (frozenFlux_smooth F.smooth hp B.δ L r)).continuous
  have hk := integrable_bulk D (pressSource_continuous F.smooth hp L r)
  have hm := integrable_bulk D (pressMass_continuous F.smooth hp L r)
  have hn := (hm.const_mul (B.m^2 * L^4)).indicator hW
  rw [mul_assoc 2,← integral_const_mul (B.m^2 * L^4),← integral_indicator hW,
    ← integral_const_mul 2,← integral_add hk (hn.const_mul 2),← integral_const_mul r,
    ← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono_ae ((hi.const_mul _).add (hj.const_mul _))
    ((hk.add (hn.const_mul _)).const_mul _) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact B.frozen_pointwise hL hr hp (subset_closure hx)

end SpatialBounds

theorem pressMass_integral_le (F : D.SpatialWeight W) (hL : 8 ≤ L) (hr : 0 ≤ r)
    (hp : ContDiff ℝ ∞ p) :
    (∫ x in W, pressMass F.f L r p x ∂D.bulk) ≤
      Real.exp (-2*A L r 1) * (r * Real.exp (9*L))^3 * (∫ x in W, p x ^ 2 ∂D.bulk) := by
  have hi := (integrable_bulk D (pressMass_continuous F.smooth hp L r)).integrableOn
    (s := W)
  have hj := (integrable_bulk D (hp.continuous.pow 2)).integrableOn (s := W)
  rw [← integral_const_mul]
  refine integral_mono_ae hi (hj.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem D.isOpen.measurableSet)] with x hx
  exact pressMass_le hL hr ⟨(F.pos x hx).le,F.upper _ (subset_closure hx)⟩ p

namespace SpatialBounds

variable {B : SpatialBounds F}

/-- Constant in the local pressure term, with λ fixed. -/
def pressLocal (B : SpatialBounds F) (L : ℝ) :=
  2 * (B.m^2 * L^4) * Real.exp (9*L)^3

/-- Elliptic estimate with no boundary condition on p. -/
theorem WallJet.elliptic [NeZero d] (H : B.WallJet L M) (hW : MeasurableSet W)
    (hL : B.threshold ≤ L) (hr : 2^4+2^8 ≤ r) (hr' : 2*M^3 ≤ r)
    (hp : ContDiff ℝ ∞ p) :
    (∫ x, pressGrad F.f L r p x ∂D.bulk) ≤ B.comparison * (
      (∫ x, pressSource F.f L r p x ∂D.bulk) / r +
      B.pressLocal L * r^2 * Real.exp (-2*A L r 1) * (∫ x in W, p x^2 ∂D.bulk) +
      M^5 * Real.exp (-2*A L r 0) / r^2 * wallError D F.f p) := by
  have h₀ := B.threshold_large hL
  have hr₀ : 0 < r := by linarith
  have hf := frozen_integral hW hL hr hp
  have hg := H.flux_integral h₀ hr' hp
  have hm := pressMass_integral_le F h₀ hr₀.le hp
  let U := Real.exp (-2*A L r 1) * (r * Real.exp (9*L))^3 * (∫ x in W, p x ^ 2 ∂D.bulk)
  have he : r * (∫ x, pressGrad F.f L r p x ∂D.bulk) ≤ B.comparison *
      ((∫ x, pressSource F.f L r p x ∂D.bulk) +
        2 * (B.m^2 * L^4) * U + wallScale L r M * wallError D F.f p) := by
    have he := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * (B.m^2 * L^4) by positivity)
    unfold U
    linarith only [hf,mul_le_mul_of_nonneg_left hg B.comparison_pos.le,
      mul_le_mul_of_nonneg_left he B.comparison_pos.le]
  apply le_of_mul_le_mul_left _ hr₀
  refine he.trans_eq ?_
  unfold pressLocal wallScale U
  field_simp

end SpatialBounds

end NavierStokes.Observability.Heat
