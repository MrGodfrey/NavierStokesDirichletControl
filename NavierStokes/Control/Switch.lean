module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter order in the final trace switch (§8, ramp and hold estimates)

The tolerance for the projected velocity must be fixed *before* the incoming
H¹ norm K is known. The factor B in the ramp bound can stand for exp of
the small exponent. The estimates below use only B ≤ 2.
-/

@[expose] public section

namespace NavierStokes.Control

private theorem small_mul {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (A : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < L ∧ t * A < ε := by
  let t := min (L/2) (ε / (|A| + 1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hm : t * (|A| + 1) ≤ ε :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < |A| + 1)).mp (min_le_right _ _)
  have ha : A < |A| + 1 := by linarith [le_abs_self A]
  exact ⟨t, ht, (min_le_left _ _).trans_lt (by linarith),
    (mul_lt_mul_of_pos_left ha ht).trans_le hm⟩

private theorem small_sq_mul {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ t : ℝ, 0 < t ∧ A * t ^ 2 < ε := by
  obtain ⟨t, ht, ht', hb⟩ := small_mul zero_lt_one hε A
  have hs : t ^ 2 ≤ t := by nlinarith
  exact ⟨t, ht, (mul_le_mul_of_nonneg_left hs hA).trans_lt (by rwa [mul_comm])⟩

/-- The split error ξ is chosen before the norm F of the regular part,
the holding time s before the radius ρ, and ρ independently of K.
The number Z stands for the squared L² norm after the ramp. -/
theorem switch_parameters {L ε C Cy : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hC : 0 ≤ C) (hy : 0 ≤ Cy) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ F : ℝ, ∃ s : ℝ, 0 < s ∧ s < L/2 ∧ s ≤ 1 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : ℝ, ∃ h : ℝ, 0 < h ∧ h < L/2 ∧
        C * (1 + K^4) * h < 1/2 ∧ h * (K + K^2)^2 < ρ^2 ∧
        ∀ B Z : ℝ, B ≤ 2 → Z ≤ C * B * (ρ^2 + h * (K + K^2)^2) →
          Cy * (Z / s + ξ^2 + s * F^2) < ε := by
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨ξ, hξ, hξ'⟩ := small_sq_mul hε' hy
  refine ⟨ξ, hξ, fun F => ?_⟩
  obtain ⟨s, hs, hs', hsf⟩ := small_mul (lt_min (by positivity : 0 < L/2) zero_lt_one)
    hε' (Cy * F^2)
  obtain ⟨ρ, hρ, hρ'⟩ := small_sq_mul (show 0 < ε / 3 * s by positivity)
    (show 0 ≤ Cy * (4 * C) by positivity)
  refine ⟨s, hs, (lt_min_iff.mp hs').1, (lt_min_iff.mp hs').2.le, ρ, hρ, fun K => ?_⟩
  obtain ⟨H, hH, hH', hexp⟩ := small_mul (show 0 < L/2 by positivity)
    (show (0 : ℝ) < 1/2 by norm_num) (C * (1 + K^4))
  obtain ⟨h, hh, hh', hramp⟩ := small_mul hH (show 0 < ρ^2 by positivity) ((K + K^2)^2)
  have htime : C * (1 + K^4) * h < 1/2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hh'.le (by positivity)).trans_lt hexp
  refine ⟨h, hh, hh'.trans hH', htime, hramp, fun B Z hB hZ => ?_⟩
  have hz : Z ≤ 4 * C * ρ^2 := by
    calc
      Z ≤ C * B * (ρ^2 + h * (K + K^2)^2) := hZ
      _ ≤ C * 2 * (ρ^2 + h * (K + K^2)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hC) (by positivity)
      _ ≤ C * 2 * (ρ^2 + ρ^2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hramp.le _) (by positivity)
      _ = 4 * C * ρ^2 := by ring
  have hz' : Cy * (Z / s) < ε/3 := by
    rw [← mul_div_assoc, div_lt_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left hz hy).trans_lt (by linarith)
  linarith only [hz', hsf, hξ']

end NavierStokes.Control
