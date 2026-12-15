module

public import NavierStokes.Observability.HeatCoercive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scalar heat Carleman estimate on compact time subintervals

The only observation term is the zeroth order mass on W. We retain
the signed energy difference so that the estimate can be applied either
with time cutoffs or by proving endpoint decay of the weighted energy.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

namespace SpatialBounds

variable {W : Set (Point d)} {F : D.SpatialWeight W} (B : SpatialBounds F)
    {l L s r R t : ℝ} {u y : ℝ → Point d → ℝ}

theorem scaledMass_regular (hu : Regular (Ioo 0 l) u) (L s : ℝ) :
    Regular (Ioo 0 l) (fun t => B.scaledMass (u t) L s l t) :=
  ((Regular.const isOpen_Ioo (B.m^2 * L^4)).mul
    ((weight_regular F.smooth L s l).pow 3)).mul (hu.pow 2)

theorem target_regular (hu : Regular (Ioo 0 l) u) (L s : ℝ) :
    Regular (Ioo 0 l) (fun t => B.target (u t) (dt u t) L s l t) := by
  have ha := phase_regular F.smooth L s l
  have hx := weight_regular F.smooth L s l
  have hg : Regular (Ioo 0 l) (fun t x => ‖gradient (u t) x‖^2) := by
    simpa only [funext (dot_self _)] using hu.dot hu
  exact ((B.scaledMass_regular hu L s).add
    (((Regular.const isOpen_Ioo (B.δ * L^2)).mul hx).mul hg)).add
    ((((hu.plus ha.potential).pow 2).add ((hu.minus ha).pow 2)).div_const 2)

theorem scaledMass_restricted (hu : Regular (Ioo 0 l) u)
    (L s : ℝ) (hI : Icc r R ⊆ Ioo 0 l) :
    IntegrableOn (fun t => ∫ x in W, B.scaledMass (u t) L s l t x ∂D.bulk) (Ioc r R) := by
  let H := fun t => B.scaledMass (u t) L s l t
  have hm : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc r R)).prod (D.bulk.restrict W)) := by
    apply ((B.scaledMass_regular hu L s).integrable D hI).mono_measure
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  exact hm.integral_prod_left

private theorem lower_integral (hW : MeasurableSet W) (hL : B.threshold ≤ L)
    (hs : l^4+l^8 ≤ s) (hu : Regular (Ioo 0 l) u) (ht : t ∈ Ioo 0 l) :
    let a := phase F.f L s l
    let V := potential a
    (∫ x, B.target (u t) (dt u t) L s l t x ∂D.bulk) ≤
      (∫ x, gain (u t) (dt u t) (a t) (V t) (shifted F.f B.δ L s l t) (dt V t) x ∂D.bulk) +
      2 * ∫ x in W, B.scaledMass (u t) L s l t x ∂D.bulk := by
  have ha := phase_regular F.smooth L s l
  have hh := shifted_regular F.smooth B.δ L s l
  have hg := integrable_bulk D ((hu.gain ha ha.potential hh).slice ht).continuous
  have hm := integrable_bulk D ((B.scaledMass_regular hu L s).slice ht).continuous
  have hT := integrable_bulk D ((B.target_regular hu L s).slice ht).continuous
  dsimp only
  rw [← integral_indicator hW,← integral_const_mul,← integral_add hg
    ((hm.indicator hW).const_mul 2)]
  apply integral_mono_ae hT (hg.add ((hm.indicator hW).const_mul 2))
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact B.lower hL hs ht (u t) (dt u t) (subset_closure hx)

private theorem lower_spacetime (hW : MeasurableSet W) (hL : B.threshold ≤ L)
    (hs : l^4+l^8 ≤ s) (hu : Regular (Ioo 0 l) u) (hI : Icc r R ⊆ Ioo 0 l) :
    let a := phase F.f L s l
    let V := potential a
    (∫ t in Ioc r R, ∫ x, B.target (u t) (dt u t) L s l t x ∂D.bulk) ≤
      (∫ t in Ioc r R, ∫ x,
        gain (u t) (dt u t) (a t) (V t) (shifted F.f B.δ L s l t) (dt V t) x ∂D.bulk) +
      2 * ∫ t in Ioc r R, ∫ x in W, B.scaledMass (u t) L s l t x ∂D.bulk := by
  have ha := phase_regular F.smooth L s l
  have hh := shifted_regular F.smooth B.δ L s l
  have hg := (hu.gain ha ha.potential hh).integrable_mass D hI
  have hm := B.scaledMass_restricted hu L s hI
  have hT := (B.target_regular hu L s).integrable_mass D hI
  dsimp only
  rw [← integral_const_mul,← integral_add hg (hm.const_mul 2)]
  apply integral_mono_ae hT (hg.add (hm.const_mul 2))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact B.lower_integral hW hL hs hu (hI (Ioc_subset_Icc_self ht))

theorem scaledMass_eq (y : ℝ → Point d → ℝ) (L s l t : ℝ) (x : Point d) :
    B.scaledMass (conjugate (phase F.f L s l) y t) L s l t x =
      B.m^2 * L^4 * (massWeight L (q s l t) (F.f x) * y t x ^ 2) := by
  unfold scaledMass conjugate weight phase massWeight
  rw [mul_pow (Real.exp _),sq (Real.exp _),← Real.exp_add,
    show -A L (q s l t) (F.f x) + -A L (q s l t) (F.f x) =
      -2 * A L (q s l t) (F.f x) by ring]
  ring

/-- A weighted heat estimate with an interior zeroth-order observation.
The time-interval endpoints are strictly inside (0,l). -/
theorem carleman_interval [NeZero d] (hW : MeasurableSet W)
    (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (hy : Regular (Ioo 0 l) y) (hz : ∀ t ∈ Ioo 0 l, ∀ x ∈ frontier D.carrier, y t x = 0)
    (hr : r ≤ R) (hI : Icc r R ⊆ Ioo 0 l) :
    let a := phase F.f L s l
    let u := conjugate a y
    let V := potential a
    (∫ t in Ioc r R, ∫ x, B.target (u t) (dt u t) L s l t x ∂D.bulk) +
      ((∫ x, energy (u R) (V R) x ∂D.bulk) - ∫ x, energy (u r) (V r) x ∂D.bulk) ≤
      (∫ t in Ioc r R, ∫ x, Real.exp (-2 * a t x) * (dt y t x - lap (y t) x)^2 ∂D.bulk) +
      2 * (B.m^2 * L^4) *
        ∫ t in Ioc r R, ∫ x in W, massWeight L (q s l t) (F.f x) * y t x ^ 2 ∂D.bulk := by
  have ha := phase_regular F.smooth L s l
  have hh := shifted_regular F.smooth B.δ L s l
  have hw := weighted_heat ha hy hh hr hI hz (fun _ ht => phase_normal F (B.threshold_large hL) hs ht)
  have hl := B.lower_spacetime hW hL hs (ha.conjugate hy) hI
  have he (t) :
      (∫ x in W, B.scaledMass (conjugate (phase F.f L s l) y t) L s l t x ∂D.bulk) =
      B.m^2 * L^4 * ∫ x in W, massWeight L (q s l t) (F.f x) * y t x ^ 2 ∂D.bulk := by
    simp_rw [B.scaledMass_eq y L s l t]
    exact integral_const_mul _ _
  simp_rw [he] at hl
  rw [integral_const_mul] at hl
  dsimp only at *
  linarith only [hw,hl]

end SpatialBounds

end NavierStokes.Observability.Heat
