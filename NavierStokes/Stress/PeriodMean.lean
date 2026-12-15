module

public import NavierStokes.Stress.TorqueIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual normalized period integral for the torque calculation

Translation by π/n negates the n-th sine and cosine when n is nonzero.
The shift does not change an integral over a full period. Oriented
intervals allow the same proof for positive and negative frequencies.
-/

@[expose] public section

namespace NavierStokes.Stress.Torque

noncomputable section

open MeasureTheory Real

/-- Integrating a periodic function over a whole period does not depend
on the starting angle. -/
theorem integral_shift (f : ℝ → ℝ) (hf : Continuous f) (T a : ℝ)
    (period : ∀ x, f (x + T) = f x) :
    (∫ x in 0..T, f (x + a)) = ∫ x in 0..T, f x := by
  have tail : (∫ x in T..T + a, f x) = ∫ x in 0..a, f x := by
    rw [add_comm T a]
    simpa only [period, zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := a) f T).symm
  have left := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a (T + a)) (μ := volume)
  have right := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T (T + a)) (μ := volume)
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  linarith only [tail, left, right]

theorem integral_zero_of_shift (f : ℝ → ℝ) (hf : Continuous f) (T a : ℝ)
    (period : ∀ x, f (x + T) = f x) (flip : ∀ x, f (x + a) = -f x) :
    (∫ x in 0..T, f x) = 0 := by
  have h := integral_shift f hf T a period
  simp only [flip, intervalIntegral.integral_neg] at h
  linarith only [h]

/-- The angle average with the paper's normalization. -/
def periodIntegral : C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ θ in 0..2 * π, f θ) / (2 * π)
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
      (g.continuous.intervalIntegrable _ _), add_div]
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    ring

theorem periodIntegral_apply (f : C(ℝ, ℝ)) :
    periodIntegral f = (∫ θ in 0..2 * π, f θ) / (2 * π) := rfl

theorem period_cos (n : ℤ) :
    periodIntegral (cosMode n) = if n = 0 then 1 else 0 := by
  rw [periodIntegral_apply]
  split
  · subst n
    simp [cosMode, intervalIntegral.integral_const, Real.pi_ne_zero]
  · rename_i hn
    have h : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    suffices hz : (∫ θ in 0..2 * π, cosMode n θ) = 0 by rw [hz, zero_div]
    apply integral_zero_of_shift _ (cosMode n).continuous _ (π / (n : ℝ))
    · intro θ
      simp [cosMode, mul_add, Real.cos_add_int_mul_two_pi]
    · intro θ
      simp [cosMode, mul_add, mul_div_cancel₀ _ h, Real.cos_add_pi]

theorem period_sin (n : ℤ) : periodIntegral (sinMode n) = 0 := by
  rw [periodIntegral_apply]
  by_cases hn : n = 0
  · subst n
    simp [sinMode]
  have h : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  suffices hz : (∫ θ in 0..2 * π, sinMode n θ) = 0 by rw [hz, zero_div]
  apply integral_zero_of_shift _ (sinMode n).continuous _ (π / (n : ℝ))
  · intro θ
    simp [sinMode, mul_add, Real.sin_add_int_mul_two_pi]
  · intro θ
    simp [sinMode, mul_add, mul_div_cancel₀ _ h, Real.sin_add_pi]

def periodMean : Mean where
  avg := periodIntegral
  cos := period_cos
  sin := period_sin

namespace Surface

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup G]
variable (S : Surface V G)

/-- Explicit angle integral of the paired normal and tangential wall waves. -/
theorem wall_integral {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (z w : V × V) :
    (∫ θ in 0..2 * π, S.B
      (wave n (S.normal n z) θ + wave m (S.normal m w) θ)
      (wave n (S.tangentMode z) θ + wave m (S.tangentMode w) θ)) / (2 * π) =
      S.torque n z + S.torque m w := by
  simp only [← wall_apply]
  exact S.wall_mean_two periodMean hn hm hne z w

/-- Eq:spinmean with the genuine normalized interval integral. -/
theorem cancel_integral {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (x : V) (hx : S.K x ≠ 0) (χ τ : ℝ) (cut : τ ≠ 0 → χ = 1) :
    (∫ θ in 0..2 * π, S.wall n m ((χ - τ / 4) • S.unitMode n x 1)
      ((χ + τ / 4) • S.unitMode m x (-1)) θ) / (2 * π) = -τ :=
  S.cancel periodMean hn hm hne x hx χ τ cut

/-- Scaled cancellation at lines 3545–3555. No averaging interface remains
as a hypothesis, and the integrand is the explicit surface pairing. -/
theorem cancel_scaled_integral {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (x : V) (hx : S.K x ≠ 0) (χ τ r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (cut : τ ≠ 0 → χ = 1) :
    let z := (Real.sqrt (r / δ) * (χ - τ / (4 * r))) • S.unitMode n x 1
    let w := (Real.sqrt (r / δ) * (χ + τ / (4 * r))) • S.unitMode m x (-1)
    δ * ((∫ θ in 0..2 * π, S.B
      (wave n (S.normal n z) θ + wave m (S.normal m w) θ)
      (wave n (S.tangentMode z) θ + wave m (S.tangentMode w) θ)) / (2 * π)) = -τ := by
  simp only [← wall_apply]
  exact S.cancel_scaled periodMean hn hm hne x hx χ τ r δ hr hδ cut

end Surface
end
end NavierStokes.Stress.Torque
