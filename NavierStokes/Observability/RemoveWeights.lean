module

public import NavierStokes.Observability.WeightedMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Removing the Carleman weights on short observation intervals

The theorem below is the cost calculation given a weighted mass
inequality and the energy propagation estimate. The adjoint trajectory
is parametrized in reversed time, so its observed endpoint is U l.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Observability

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {κ L l t E C : ℝ}
  {U : D.Path} {W : Set (Point d)}

/-- State part of the weighted estimate. -/
def state (F : D.SpatialWeight W) (κ L l t : ℝ) (u : D.Velocity) :=
  mass D (fun x => massWeight L (q (scale κ l) l t) (F.f x)) u

/-- Restricted observation part of the weighted estimate. -/
def observed (F : D.SpatialWeight W) (B : Set (Point d)) (κ L l t : ℝ) (u : D.Velocity) :=
  ∫ x in B, obsWeight L (q (scale κ l) l t) (F.f x) * ‖u x‖ ^ 2 ∂D.bulk

private theorem aeval (F : D.SpatialWeight W) :
    ∀ᵐ x ∂D.bulk, F.f x ∈ Icc 0 1 := by
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact ⟨(F.pos x hx).le,F.upper x (subset_closure hx)⟩

theorem state_integrable (F : D.SpatialWeight W) (hκ : 1 ≤ κ) (hL : 8 ≤ L)
    (hU : ContinuousOn U (Icc 0 l)) :
    IntegrableOn (fun t => state F κ L l t (U t)) (Ioc 0 l) := by
  apply mass_integrableOn (K := fun t x => massWeight L (q (scale κ l) l t) (F.f x)) hU
    (C := bound L 3) (by unfold bound; positivity)
  · intro t _
    apply Continuous.aestronglyMeasurable
    have := F.smooth.continuous
    unfold massWeight A X β
    fun_prop
  · intro t ht
    filter_upwards [aeval F] with x hx using
      mass_bounds hL (zero_le_one.trans (one_le_q (scale_lower hκ l) ht)) hx
  · refine ae_of_all _ (fun x => ?_)
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have h := (q_deriv (scale κ l) ht).continuousAt
    unfold massWeight A X
    fun_prop

theorem observed_le (F : D.SpatialWeight W) (B : Set (Point d)) (hκ : 1 ≤ κ)
    (hL : 8 ≤ L) (ht : t ∈ Ioo 0 l) (u : D.Velocity) :
    observed F B κ L l t u ≤ bound L 16 * ∫ x in B, ‖u x‖ ^ 2 ∂D.bulk := by
  have h : ∀ᵐ x ∂D.bulk.restrict B,
      obsWeight L (q (scale κ l) l t) (F.f x) ∈ Icc 0 (bound L 16) := by
    filter_upwards [ae_restrict_of_ae (aeval F)] with x hx using
      obs_bounds hL (zero_le_one.trans (one_le_q (scale_lower hκ l) ht)) hx
  rw [observed,← integral_const_mul]
  apply integral_mono_of_nonneg _ (((int_sq D u).restrict).const_mul _)
  · filter_upwards [h] with x hx using mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  · filter_upwards [h] with x hx using mul_nonneg hx.1 (sq_nonneg _)

theorem state_lower (F : D.SpatialWeight W) (hκ : 1 ≤ κ) (hL : 8 ≤ L)
    (hl : l ∈ Ioc 0 1) (ht : t ∈ Icc (l/3) (2*l/3)) (u : D.Velocity) :
    Real.exp (-(loss κ L * (l ^ 4)⁻¹)) * ‖u‖ ^ 2 ≤ state F κ L l t u := by
  have hu : t ∈ Ioo 0 l := ⟨by linarith [ht.1,hl.1],by linarith [ht.2,hl.1]⟩
  have h : ∀ᵐ x ∂D.bulk, massWeight L (q (scale κ l) l t) (F.f x) ∈ Icc 0 (bound L 3) := by
    filter_upwards [aeval F] with x hx using
      mass_bounds hL (zero_le_one.trans (one_le_q (scale_lower hκ l) hu)) hx
  have hm : Continuous (fun x => massWeight L (q (scale κ l) l t) (F.f x)) := by
    have := F.smooth.continuous
    unfold massWeight A X β
    fun_prop
  rw [← plain_mass D,← integral_const_mul]
  apply integral_mono_of_nonneg _ (weighted_integrable u hm.aestronglyMeasurable h)
  · filter_upwards [aeval F] with x hx using
      mul_le_mul_of_nonneg_right (mass_middle hκ hL hl ht hx) (sq_nonneg _)
  · exact ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private theorem ae_interior (l : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc 0 l), t ∈ Ioo 0 l := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem observed_integral_le (F : D.SpatialWeight W) (hB : MeasurableSet B)
    (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hU : ContinuousOn U (Icc 0 l)) :
    (∫ t in Ioc 0 l, observed F B κ L l t (U t)) ≤
      bound L 16 * ∫ t in Ioc 0 l, ∫ x in B, ‖U t x‖ ^ 2 ∂D.bulk := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg _ ((observation_integrableOn hU hB).const_mul _)
  · filter_upwards [ae_interior l] with t ht using observed_le F B hκ hL ht (U t)
  · filter_upwards [ae_interior l] with t ht
    exact integral_nonneg fun x => mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (by positivity)) (sq_nonneg _)

theorem state_integral_lower (F : D.SpatialWeight W) (hκ : 1 ≤ κ) (hL : 8 ≤ L)
    (hl : l ∈ Ioc 0 1) (hU : ContinuousOn U (Icc 0 l)) (hE : 0 ≤ E)
    (he : ∀ t ∈ Icc (l/3) (2*l/3), ‖U l‖ ^ 2 ≤ E * ‖U t‖ ^ 2) :
    (l/3) * (Real.exp (-(loss κ L * (l ^ 4)⁻¹)) * ‖U l‖ ^ 2) ≤
      E * ∫ t in Ioc 0 l, state F κ L l t (U t) := by
  have hs : Ioc (l/3) (2*l/3) ⊆ Ioc 0 l :=
    Ioc_subset_Ioc (by linarith [hl.1]) (by linarith [hl.1])
  have hI := state_integrable F hκ hL hU
  have hn : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ state F κ L l t (U t) := by
    filter_upwards [ae_interior l] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [aeval F] with x hx using mul_nonneg
      (mass_bounds hL (zero_le_one.trans (one_le_q (scale_lower hκ l) ht)) hx).1 (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hI hn
    (ae_of_all _ (fun _ hz => hs hz))) hE)
  rw [← integral_const_mul]
  have hlen : (l/3) = volume.real (Ioc (l/3) (2*l/3)) := by
    rw [Real.volume_real_Ioc_of_le (by linarith [hl.1])]
    ring
  conv_lhs => rw [hlen,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_of_nonneg _ ((hI.mono_set hs).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hc := Ioc_subset_Icc_self ht
    exact (mul_le_mul_of_nonneg_left (he t hc) (Real.exp_pos _).le).trans
      ((mul_left_comm _ E _).le.trans
        (mul_le_mul_of_nonneg_left (state_lower F hκ hL hl hc (U t)) hE))
  · exact ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Cost parameter. E is the energy propagation constant on the middle
third. C includes the powers of λ and all fixed prefactors on observations. -/
def cost (κ L E C : ℝ) := loss κ L + 3 * (E * (C * bound L 16))

private theorem absorb {a b y z : ℝ} (hl : l ∈ Ioc 0 1) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h : (l/3) * (Real.exp (-(a * (l^4)⁻¹)) * y) ≤ b * z) :
    y ≤ Real.exp ((a + 3*b) * (l^4)⁻¹) * z := by
  have hp := hl.1
  have h' : 3 * b / l ≤ Real.exp (3 * b * (l^4)⁻¹) := by
    have ht : l^4 ≤ l := (pow_le_pow_of_le_one hp.le hl.2 (show 1 ≤ 4 by decide)).trans_eq
      (pow_one l)
    rw [← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [add_mul,Real.exp_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' hz)
    (Real.exp_pos _).le)
  rw [Real.exp_neg,← mul_assoc,mul_comm (l/3),mul_assoc,inv_mul_le_iff₀ (Real.exp_pos _)] at h
  rw [show 3*b/l*z = b*z / (l/3) by field_simp,← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- Short-time observability follows from just the mass terms of the
weighted inequality, plus the usual energy propagation to the endpoint.
Both the time scale and the exponential constant are explicit. -/
theorem remove_weights (F : D.SpatialWeight W) (hB : MeasurableSet B)
    (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1) (hU : ContinuousOn U (Icc 0 l))
    (hE : 0 ≤ E) (he : ∀ t ∈ Icc (l/3) (2*l/3), ‖U l‖ ^ 2 ≤ E * ‖U t‖ ^ 2)
    (hC : 0 ≤ C)
    (hw : (∫ t in Ioc 0 l, state F κ L l t (U t)) ≤
      C * ∫ t in Ioc 0 l, observed F B κ L l t (U t)) :
    ‖U l‖ ^ 2 ≤ Real.exp (cost κ L E C * (l ^ 4)⁻¹) *
      ∫ t in Ioc 0 l, ∫ x in B, ‖U t x‖ ^ 2 ∂D.bulk := by
  unfold cost
  apply absorb hl (by unfold bound; positivity)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  refine (state_integral_lower F hκ hL hl hU hE he).trans ?_
  rw [mul_assoc E,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (hw.trans
    (mul_le_mul_of_nonneg_left (observed_integral_le F hB hκ hL hU) hC)) hE

end NavierStokes.Observability
