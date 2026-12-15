module

public import NavierStokes.Remainder.MassRate
public import NavierStokes.Energy.BootstrapBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform mass and integrated form bounds for fast remainders -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


def massFactor (C T : ℝ) := Real.exp (massGrowth C * T)

theorem massFactor_pos (C T : ℝ) : 0 < massFactor C T := Real.exp_pos _

theorem FastBounds.mass_pre (h : FastBounds i B f P a b δ C)
    (hn : Conservative i N C) (hC : 0 ≤ C) (hδ : 0 < δ) (h1 : δ ≤ 1) (hc : δ*C ≤ 1/4)
    (hab : a ≤ b) (hlen : b-a ≤ T) (hw : Evolution i N B a b 0 f w d g)
    (hpre : ∀ t ∈ Ioo a b, 2*C^2*‖i (w t)‖ < 1/8) :
    ‖i (w b)‖^2 / 4 + (∫ t in a..b, ‖w t‖^2)/2 ≤ massFactor C T * δ^2 := by
  let E (t : ℝ) := corrected i δ P w t + δ^2
  have he := hw.corrected_ac (δ := δ) hab h.primitive
  have hk : AbsolutelyContinuousOnInterval (fun _ => δ^2) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have hm : AbsolutelyContinuousOnInterval E a b := he.add hk
  have hs := Real.sq_sqrt (massGrowth_nonneg hC)
  have hd : ∀ᵐ t ∂timeMeasure a b, HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ Real.sqrt (massGrowth C) ^ 2 * E t - ‖w t‖^2/2 := by
    filter_upwards [hw.stokes.derivative hab,hw.adjoint,hw.equation,
      ae_restrict_of_ae he.ae_differentiableAt,ae_restrict_mem measurableSet_Ioo]
      with t hp hq hf ha ht
    have hr := (ha (Icc_subset_uIcc (Ioo_subset_Icc_self ht))).hasDerivAt
    have hx : HasDerivAt E (deriv (corrected i δ P w) t) t := hr.add_const _
    rw [hx.deriv,hs]
    exact ⟨hx,h.energy_rate hn hC hδ h1 hc ht hq hf hp (hpre _ ht).le⟩
  have hY := Linear.energy_scalar hab hm (G := fun t => ‖w t‖^2/2)
    ((hw.continuous.norm.pow 2).div_const _) (fun _ _ => by positivity) hd
  have ha : E a = δ^2 := by simp [E,corrected,Energy.modifiedEnergy,hw.initial]
  rw [intervalIntegral.integral_div,ha,hs] at hY
  have h₁ : ‖i (w b)‖^2/4 ≤ E b := (h.energy_below hδ hc w (right_mem_Icc.mpr hab)).trans
    (le_add_of_nonneg_right (sq_nonneg _))
  exact (add_le_add_left h₁ _).trans (hY.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen (massGrowth_nonneg hC))) (sq_nonneg _)))

theorem Evolution.prefix (hw : Evolution i N B a b x f w d g) (ht : t ∈ Icc a b) :
    Evolution i N B a t x f w d g := by
  simpa only [hw.initial] using hw.restrict le_rfl ht.1 ht.2

theorem FastBounds.mass (h : FastBounds i B f P a b δ C)
    (hn : Conservative i N C) (hC : 0 ≤ C) (hδ : 0 < δ) (h1 : δ ≤ 1) (hc : δ*C ≤ 1/4)
    (hab : a ≤ b) (hlen : b-a ≤ T) (hw : Evolution i N B a b 0 f w d g)
    (hsmall : (2*C^2)^2 * (4*massFactor C T*δ^2) < (1/8)^2) :
    ‖i (w b)‖^2 / 4 + (∫ t in a..b, ‖w t‖^2)/2 ≤ massFactor C T * δ^2 := by
  have hh : ContinuousOn (fun t => 2*C^2*‖i (w t)‖) (Icc a b) :=
    continuousOn_const.mul (i.continuous.comp_continuousOn hw.continuous).norm
  have hb : ∀ t ∈ Icc a b, 2*C^2*‖i (w t)‖ < 1/8 := by
    refine Energy.below_barrier hh (by simp [hw.initial]) ?_
    intro t ht hpre
    have hm := (h.restrict le_rfl ht.1 ht.2).mass_pre hn hC hδ h1 hc ht.1
      ((sub_le_sub ht.2 (le_refl a)).trans hlen) (hw.prefix ht) hpre
    have hi := intervalIntegral.integral_nonneg (μ := volume) ht.1 (f := fun t => ‖w t‖^2)
      (fun _ _ => sq_nonneg _)
    have hu : ‖i (w t)‖^2 ≤ 4*massFactor C T*δ^2 := by linarith only [hm,hi]
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_lt hsmall
  exact h.mass_pre hn hC hδ h1 hc hab hlen hw (fun _ ht => hb _ (Ioo_subset_Icc_self ht))

end NavierStokes.Remainder
