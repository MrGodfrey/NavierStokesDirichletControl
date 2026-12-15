module

public import NavierStokes.Energy.DriftEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the work of a family of drifts

The coefficient in front of the kinetic norm is uniform along a
compact family of lifts. We use the estimate twice, with different
families on the rising and stationary portions of the lift.
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap

namespace NavierStokes.Domain

private theorem absorb_work {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (v : E) {C p q : ℝ}
    (h : ‖f‖ ^ 2 ≤ 2 * q ^ 2 + 1/16 * ‖v‖ ^ 2 + C * p ^ 2) :
    2 * f v + 2 * p ^ 2 ≤ ‖v‖ ^ 2 / 2 + (2 + 4*C) * p ^ 2 + 8 * q ^ 2 := by
  have hf : f v ≤ ‖f‖ * ‖v‖ := (le_abs_self _).trans (f.le_opNorm v)
  linarith only [hf, h, sq_nonneg (‖v‖ - 4 * ‖f‖)]

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

theorem driftWork_le {B : ℝ → D.Drift} (hB : ContinuousOn B (Icc 0 1)) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ t ∈ Icc 0 1, ∀ (q : D.VDual) (v : D.VGraph),
      2 * (q + B t (D.VEmbedFour hd v)) v + 2 * ‖D.VEmbed v‖ ^ 2 ≤
        ‖v‖ ^ 2 / 2 + α * ‖D.VEmbed v‖ ^ 2 + 8 * ‖q‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := D.driftForce_sq_le hd hB (show (0 : ℝ) < 1/16 by positivity)
  exact ⟨2 + 4*C,by positivity,fun t ht q v => absorb_work (E := D.VGraph)
    (q + B t (D.VEmbedFour hd v)) v (h t ht q v)⟩

private theorem dual_norm_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(0 : StrongDual ℝ E)‖ = 0 := norm_zero

theorem holdWork_le (B : D.Drift) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ (q : D.VDual) (v : D.VGraph),
      2 * (q + B (D.VEmbedFour hd v)) v + 2 * ‖D.VEmbed v‖ ^ 2 ≤
        ‖v‖ ^ 2 / 2 + β * ‖D.VEmbed v‖ ^ 2 + 2 * |q v| := by
  obtain ⟨β,hβ,h⟩ := D.driftWork_le hd (B := fun _ => B) continuousOn_const
  refine ⟨β,hβ,fun q v => ?_⟩
  have ha := h 0 (left_mem_Icc.mpr zero_le_one) 0 v
  rw [zero_add, dual_norm_zero D.VGraph, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at ha
  rw [add_apply]
  linarith only [ha,le_abs_self (q v)]

end NavierStokes.Domain
