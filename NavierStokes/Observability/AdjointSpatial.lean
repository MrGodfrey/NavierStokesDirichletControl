module

public import NavierStokes.Observability.AdjointSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Spatial integration of the physical source estimates

Accumulate all velocity components before applying the elliptic
estimate. This retains a single pressure-gradient term and one
weighted first-order velocity integral.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M L r : ℝ} {O : Domain d} {F : D.SpatialWeight O.carrier}
    {W : Set (Point d)} {η : Point d → ℝ}

namespace Slice

variable (S : Slice D M)

def jetMass (η : Point d → ℝ) (L r : ℝ) :=
  ∫ x, Real.exp (-2 * A L r (η x)) * velocityJet S.u x ∂D.bulk

def heatMass (η : Point d → ℝ) (L r : ℝ) :=
  ∑ i, ∫ x, Real.exp (-2 * A L r (η x)) * (S.T i x - lap (S.u i) x)^2 ∂D.bulk

def localMassSum (O : Domain d) (η : Point d → ℝ) (L r : ℝ) :=
  ∑ i, ∫ x in O.carrier, massWeight L r (η x) * S.u i x ^ 2 ∂D.bulk

def stateMass (L r : ℝ) :=
  Real.exp (-2*A L r 0) * r^3 * velocityObservation D univ S.u

theorem jetMass_nonneg (η : Point d → ℝ) (L r : ℝ) : 0 ≤ S.jetMass η L r :=
  integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (velocityJet_nonneg _ x)

theorem weight_cont (hη : ContDiff ℝ ∞ η) (L r : ℝ) :
    Continuous (fun x => Real.exp (-2 * A L r (η x))) := by
  have h := hη.continuous
  unfold A β
  fun_prop

theorem jetMass_integrable (hη : ContDiff ℝ ∞ η) (L r : ℝ) :
    Integrable (fun x => Real.exp (-2 * A L r (η x)) * velocityJet S.u x) D.bulk := by
  have hv : Continuous (velocityJet S.u) := continuous_finsetSum _ (fun i _ =>
    ((grad_smooth (S.smooth i)).continuous.norm.pow 2).add ((S.smooth i).continuous.pow 2))
  exact integrable_bulk D ((weight_cont hη L r).mul hv)

theorem press_integral (hη : ContDiff ℝ ∞ η) (L r : ℝ) :
    (∫ x, pressSource η L r S.shifted x ∂D.bulk) ≤
      9 * (d:ℝ)^4 * M^2 * S.jetMass η L r := by
  rw [jetMass,← integral_const_mul]
  refine integral_mono_ae (integrable_bulk D
    (pressSource_continuous hη S.shifted_smooth L r)) ((S.jetMass_integrable hη L r).const_mul _) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  simp only [pressSource]
  rw [mul_left_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (S.shifted_bound hx) (Real.exp_pos _).le

theorem heat_integral (hη : ContDiff ℝ ∞ η) (L r : ℝ) :
    S.heatMass η L r ≤ 8 * (d:ℝ)^3 * M^2 * S.jetMass η L r +
      2 * ∫ x, pressGrad η L r S.shifted x ∂D.bulk := by
  have hi (i) : Integrable (fun x : Point d =>
      Real.exp (-2 * A L r (η x)) * (S.T i x - lap (S.u i) x)^2) D.bulk :=
    integrable_bulk D ((weight_cont hη L r).mul
      (((S.TJet i).smooth.sub (lap_smooth (S.smooth i))).continuous.pow 2))
  have hj := (S.jetMass_integrable hη L r).const_mul (8 * (d:ℝ)^3 * M^2)
  have hk := (integrable_bulk D
    (pressGrad_continuous hη S.shifted_smooth L r)).const_mul 2
  unfold heatMass jetMass
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul,
    ← integral_const_mul,← integral_add hj hk]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (hj.add hk) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  simp only [pressGrad,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (S.heat_bound hx)
    (Real.exp_pos (-2 * A L r (η x))).le).trans_eq (by ring)

theorem local_le (F : D.SpatialWeight O.carrier) (hL : 8 ≤ L) (hr : 0 ≤ r)
    (ho : O.carrier ⊆ W) :
    S.localMassSum O F.f L r ≤ bound L 3 * velocityObservation D W S.u := by
  have hi (i) : Integrable (fun x => S.u i x ^ 2) D.bulk :=
    integrable_bulk D ((S.smooth i).continuous.pow 2)
  have hj (i) : Integrable (fun x => massWeight L r (F.f x) * S.u i x ^ 2)
      (D.bulk.restrict O.carrier) :=
    (integrable_bulk D (pressMass_continuous F.smooth (S.smooth i) L r)).integrableOn
  rw [localMassSum,velocityObservation,integral_finsetSum _ (fun i _ =>
    (hi i).integrableOn),Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have he : (∫ x in O.carrier, S.u i x ^ 2 ∂D.bulk) ≤ (∫ x in W, S.u i x ^ 2 ∂D.bulk) :=
    setIntegral_mono_set (hi i).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => ho hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by unfold bound; positivity))
  rw [← integral_const_mul]
  refine integral_mono_ae (hj i) (((hi i).integrableOn (s := O.carrier)).const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem D.isOpen.measurableSet)] with x hx
  exact mul_le_mul_of_nonneg_right
    (mass_bounds hL hr ⟨(F.pos x hx).le,F.upper _ (subset_closure hx)⟩).2 (sq_nonneg _)

end Slice

end NavierStokes.Observability.Heat
