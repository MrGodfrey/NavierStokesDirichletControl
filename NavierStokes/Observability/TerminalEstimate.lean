module

public import NavierStokes.Observability.StrongEstimate
public import NavierStokes.Linear.ObservableSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the time weight for strong adjoint flows

The spatial observation already has unit weight. Only the bulk term
needs a lower bound, obtained on the middle third of the time interval.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear Domain

variable {w : ℝ → D.VGraph} {S : Set (Point d)} {L κ l t E C : ℝ}

theorem middle_mass (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1)
    (ht : t ∈ Icc (l/3) (2*l/3)) :
    Real.exp (-(loss κ L * (l ^ 4)⁻¹)) * ‖D.massInclusion (w t)‖^2 ≤
      weightedMass w κ L l t := by
  have hin : t ∈ Ioo 0 l := ⟨by linarith [ht.1,hl.1],by linarith [ht.2,hl.1]⟩
  have ho := one_le_q (scale_lower hκ l) hin
  have hA := (A_bounds hL (zero_le_one.trans ho) (left_mem_Icc.mpr zero_le_one)).2.trans
    (mul_le_mul_of_nonneg_right (q_middle hκ hl ht) (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_right
    (Real.exp_pos _).le (one_le_pow₀ ho))
  unfold loss
  linarith

theorem middle_integral (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1)
    (hI : IntegrableOn (weightedMass w κ L l) (Ioc 0 l)) (hE : 0 ≤ E)
    (he : ∀ t ∈ Icc (l/3) (2*l/3),
      ‖D.massInclusion (w l)‖^2 ≤ E * ‖D.massInclusion (w t)‖^2) :
    (l/3) * (Real.exp (-(loss κ L * (l ^ 4)⁻¹)) * ‖D.massInclusion (w l)‖^2) ≤
      E * ∫ t in Ioc 0 l, weightedMass w κ L l t := by
  have hs : Ioc (l/3) (2*l/3) ⊆ Ioc 0 l :=
    Ioc_subset_Ioc (by linarith [hl.1]) (by linarith [hl.1])
  have hn : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ weightedMass w κ L l t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using weighted_mass_nonneg hκ ht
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
        (mul_le_mul_of_nonneg_left (middle_mass (w := w) hκ hL hl hc) hE))
  · exact ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private theorem lose_third {a b y z : ℝ} (hl : l ∈ Ioc 0 1) (hb : 0 ≤ b) (hz : 0 ≤ z)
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

theorem Estimate.observable {B : Background d} {p b : ℝ} {hS : MeasurableSet S}
    (h : Estimate D B S hS p b κ L C) (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hC : 0 ≤ C) :
    ObservableWindows D B S p b κ L (C / bound L 16) hS := by
  intro a l ha hb hl M hm y w e hw
  obtain ⟨hi,hv⟩ := h _ _ ha hb hl y w e hw
  have he (t : ℝ) (ht : t ∈ Icc (l/3) (2*l/3)) :
      ‖D.massInclusion (w l)‖^2 ≤ Real.exp (M^2) * ‖D.massInclusion (w t)‖^2 := by
    have ht' : t ∈ Icc 0 l := by constructor <;> linarith only [hl.1,ht.1,ht.2]
    refine (hw.mass_bound hm ht'.1 ht'.2 le_rfl).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) hl.2)
  have hp : 0 < bound L 16 := by unfold bound; positivity
  rw [linearCost,sq (Real.exp _),← Real.exp_add,add_halves,cost,div_mul_cancel₀ _ hp.ne']
  apply lose_third hl (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  refine (middle_integral hκ hL hl hi (Real.exp_pos (M^2)).le he).trans ?_
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

end NavierStokes.Observability.Heat
