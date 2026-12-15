module

public import NavierStokes.Stress.Torque
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-frequency wall average and cancellation of a prescribed torque

The average acts on continuous real functions of the angle. We require
only its values on individual integer modes. The product identities,
the sign of the wall flux and all frequency cancellations are derived.
This is the algebra of eq:spin, eq:spinmean and lines 3545–3555.
-/

@[expose] public section

namespace NavierStokes.Stress.Torque

noncomputable section

def cosMode (n : ℤ) : C(ℝ, ℝ) :=
  ⟨fun θ => Real.cos (n * θ), Real.continuous_cos.comp (continuous_const.mul continuous_id)⟩

def sinMode (n : ℤ) : C(ℝ, ℝ) :=
  ⟨fun θ => Real.sin (n * θ), Real.continuous_sin.comp (continuous_const.mul continuous_id)⟩

structure Mean where
  avg : C(ℝ, ℝ) →ₗ[ℝ] ℝ
  cos : ∀ n, avg (cosMode n) = if n = 0 then 1 else 0
  sin : ∀ n, avg (sinMode n) = 0

namespace Mean

variable (M : Mean)

theorem products {n m : ℤ} (hn : 0 < n) (hm : 0 < m) :
    M.avg (cosMode n * cosMode m) = (if n = m then 1 / 2 else 0) ∧
    M.avg (sinMode n * sinMode m) = (if n = m then 1 / 2 else 0) ∧
    M.avg (cosMode n * sinMode m) = 0 ∧
    M.avg (sinMode n * cosMode m) = 0 := by
  have a : cosMode (n + m) = cosMode n * cosMode m - sinMode n * sinMode m := by
    ext θ
    simp [cosMode, sinMode, add_mul, Real.cos_add]
  have b : cosMode (n - m) = cosMode n * cosMode m + sinMode n * sinMode m := by
    ext θ
    simp [cosMode, sinMode, sub_mul, Real.cos_sub]
  have c : sinMode (n + m) = sinMode n * cosMode m + cosMode n * sinMode m := by
    ext θ
    simp [cosMode, sinMode, add_mul, Real.sin_add]
  have d : sinMode (n - m) = sinMode n * cosMode m - cosMode n * sinMode m := by
    ext θ
    simp [cosMode, sinMode, sub_mul, Real.sin_sub]
  have ha := congrArg M.avg a
  have hb := congrArg M.avg b
  have hc := congrArg M.avg c
  have hd := congrArg M.avg d
  simp only [M.cos, M.sin, map_add, map_sub, ite_eq_right (add_pos hn hm).ne',
    sub_eq_zero] at ha hb hc hd
  by_cases h : n = m
  · rw [ite_eq_left h] at hb ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hd]
  · rw [ite_eq_right h] at hb ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hd]

end Mean

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup G]

/-- Re(z exp(i n θ)). -/
def wave (n : ℕ) (z : V × V) (θ : ℝ) : V :=
  cosMode n θ • z.1 - sinMode n θ • z.2

namespace Surface

variable (S : Surface V G)

/-- Complex normal amplitude from eq:Bwall, namely -μ⁻¹ Lφ. -/
def normal (n : ℕ) (z : V × V) : V × V :=
  (-((mu n)⁻¹.re • S.L z.1 - (mu n)⁻¹.im • S.L z.2),
   -((mu n)⁻¹.re • S.L z.2 + (mu n)⁻¹.im • S.L z.1))

def tangentMode (z : V × V) : V × V := (S.K z.1, S.K z.2)

def product (n m : ℕ) (z w : V × V) : C(ℝ, ℝ) :=
  S.B z.1 w.1 • (cosMode n * cosMode m) - S.B z.1 w.2 • (cosMode n * sinMode m) -
  S.B z.2 w.1 • (sinMode n * cosMode m) + S.B z.2 w.2 • (sinMode n * sinMode m)

theorem product_apply (n m : ℕ) (z w : V × V) (θ : ℝ) :
    S.product n m z w θ = S.B (wave n z θ) (wave m w θ) := by
  simp [product, wave, map_sub, map_smul]
  ring

theorem product_mean (M : Mean) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (z w : V × V) :
    M.avg (S.product n m z w) =
      if n = m then (S.B z.1 w.1 + S.B z.2 w.2) / 2 else 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := M.products (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
  simp only [product, map_add, map_sub, map_smul, smul_eq_mul, ha, hb, hc, hd, Nat.cast_inj]
  split <;> ring

theorem wall_mean (M : Mean) {n : ℕ} (hn : 0 < n) (z : V × V) :
    M.avg (S.product n n (S.normal n z) (S.tangentMode z)) = S.torque n z := by
  rw [product_mean S M hn hn, ite_eq_left rfl]
  simp only [normal, tangentMode, map_neg, map_sub, map_add, map_smul,
    LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, torque, Complex.mul_re, spinIntegral, mixed]
  ring

/-- Pair the sum of the two normal waves with the sum of the tangential waves. -/
def wall (n m : ℕ) (z w : V × V) : C(ℝ, ℝ) :=
  S.product n n (S.normal n z) (S.tangentMode z) +
  S.product n m (S.normal n z) (S.tangentMode w) +
  S.product m n (S.normal m w) (S.tangentMode z) +
  S.product m m (S.normal m w) (S.tangentMode w)

theorem wall_apply (n m : ℕ) (z w : V × V) (θ : ℝ) :
    S.wall n m z w θ =
      S.B (wave n (S.normal n z) θ + wave m (S.normal m w) θ)
        (wave n (S.tangentMode z) θ + wave m (S.tangentMode w) θ) := by
  simp only [wall, ContinuousMap.add_apply, product_apply, map_add, LinearMap.add_apply]
  ring

theorem wall_mean_two (M : Mean) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (z w : V × V) :
    M.avg (S.wall n m z w) = S.torque n z + S.torque m w := by
  unfold wall
  simp only [map_add, wall_mean S M hn, wall_mean S M hm]
  rw [product_mean S M hn hm, product_mean S M hm hn, ite_eq_right hne, ite_eq_right hne.symm]
  simp

/-- The cutoff only has to equal one at times when the torque is nonzero. -/
theorem cancel (M : Mean) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (x : V) (hx : S.K x ≠ 0) (χ τ : ℝ) (cut : τ ≠ 0 → χ = 1) :
    M.avg (S.wall n m ((χ - τ / 4) • S.unitMode n x 1)
      ((χ + τ / 4) • S.unitMode m x (-1))) = -τ := by
  rw [wall_mean_two S M hn hm hne, torque_scale, torque_scale, torque_unit S hn x hx,
    torque_unit S hm x hx]
  by_cases h : τ = 0
  · rw [h]
    ring
  · rw [cut h]
    ring

/-- With slow-time normalization the additional factor δ in front of
the first-order force is canceled by the squared common amplitude. -/
theorem cancel_scaled (M : Mean) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (x : V) (hx : S.K x ≠ 0) (χ τ r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (cut : τ ≠ 0 → χ = 1) :
    δ * M.avg (S.wall n m
      ((Real.sqrt (r / δ) * (χ - τ / (4 * r))) • S.unitMode n x 1)
      ((Real.sqrt (r / δ) * (χ + τ / (4 * r))) • S.unitMode m x (-1))) = -τ := by
  rw [wall_mean_two S M hn hm hne, torque_scale, torque_scale, torque_unit S hn x hx,
    torque_unit S hm x hx, mul_pow, mul_pow, Real.sq_sqrt (div_pos hr hδ).le]
  by_cases h : τ = 0
  · rw [h]
    ring
  · rw [cut h]
    field_simp
    ring

end Surface
end
end NavierStokes.Stress.Torque
