module

public import NavierStokes.Strong.Control
public import NavierStokes.Strong.Tail
import Mathlib.Tactic.Linarith

/-! # Final-time smoothing on a free tail by integrating backward bounds -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


theorem average_endpoint {s t : ℝ} {g : ℝ → ℝ} (hst : s ≤ t)
    (hg : ContinuousOn g (Icc s t)) (hh : ∀ y ∈ Icc s t, g t ≤ 4 * g y)
    (hn : 0 ≤ g t) :
    (t-s) * g t ^ 2 ≤ 16 * ∫ y in s..t, g y ^ 2 := by
  have hi : IntervalIntegrable (fun y => g y ^ 2) volume s t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hst]; exact hg.pow 2)
  have he := intervalIntegral.integral_mono_on hst
    (intervalIntegrable_const (c := g t ^ 2)) (hi.const_mul (16 : ℝ))
    (fun y hy => show g t ^ 2 ≤ 16 * g y ^ 2 by
      have h := pow_le_pow_left₀ hn (hh y hy) 2
      linarith only [h])
  rwa [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at he

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {B C : ℝ → Domain.HilbertMap D.VGraph D.Velocity} {u : ℝ → D.VGraph} {e l : ℝ → D.Velocity}
    {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b} {R : Response A N}

variable {q : Force D.Velocity a b} {m s t M : ℝ}

set_option maxHeartbeats 600000

theorem Perturbation.smoothing_sq (h : Perturbation hd B a b x f w d q m)
    (hp : Propagates w f a b) (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) B s t M)
    (hf : ∀ᵐ r ∂timeMeasure s t, f r = 0) :
    (t-s) * ‖w t‖^2 ≤ 16 * (Real.exp (M^2*(t-s)) * ‖D.VEmbed (w s)‖^2) := by
  have he := h.mass_tail ha hst hb hB hf
  unfold Kinetic at he
  have hc := h.equation.strong.continuous.mono (Icc_subset_Icc ha hb)
  refine (average_endpoint hst hc.norm ?_ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg _)).trans he) (by norm_num))
  intro y hy
  exact hp (ha.trans hy.1) hy.2 hb
    (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo hy.1 le_rfl)) hf)

theorem Perturbation.smoothing (h : Perturbation hd B a b x f w d q m)
    (hp : Propagates w f a b) (ha : a ≤ s) (hst : s < t) (hb : t ≤ b)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) B s t M)
    (hf : ∀ᵐ r ∂timeMeasure s t, f r = 0) :
    ‖w t‖ ≤ 4 * Real.exp (M^2*(t-s)/2) * ‖D.VEmbed (w s)‖ / Real.sqrt (t-s) := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 (sub_pos.mpr hst))]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hst.le),mul_pow,mul_pow,← Real.exp_nat_mul]
  have hl := h.smoothing_sq hp ha hst.le hb hB hf
  rw [show (↑(2 : ℕ) : ℝ) * (M ^ 2 * (t-s)/2) = M ^ 2 * (t-s) by push_cast; ring]
  linarith only [hl]

end NavierStokes.Strong
