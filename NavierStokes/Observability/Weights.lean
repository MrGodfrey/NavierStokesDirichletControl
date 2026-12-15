module

public import NavierStokes.Observability.TimeWeight
public import NavierStokes.Observability.SpatialWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pointwise Carleman weights and estimates independent of the time length

We take m = 8 and max η⁰ = 1 in the weights of Fernández-Cara,
Guerrero, Imanuvilov and Puel (2004), formulas (6) and (7),
DOI 10.1016/j.crma.2003.12.016. The variable r stands for the scaled
time factor q, and u for η⁰(x). The powers of λ can remain outside
the integrals because λ is fixed independently of l.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Observability

/-- Spatial exponential. -/
def β (L u : ℝ) := Real.exp (L * (8 + u))

/-- The scaled weight sξ. -/
def X (L r u : ℝ) := r * β L u

/-- The scaled weight sα. -/
def A (L r u : ℝ) := r * (Real.exp (10*L) - β L u)

/-- Zeroth order energy weight without λ⁴. -/
def massWeight (L r u : ℝ) := Real.exp (-2 * A L r u) * X L r u ^ 3

/-- Observation weight without λ⁴⁰. The extrema of α are attained at
the level one and the zero level of η⁰ respectively. -/
def obsWeight (L r u : ℝ) :=
  Real.exp (-8 * A L r 1 + 6 * A L r 0) * X L r u ^ 16

variable {κ l t s L u r : ℝ}

theorem β_bounds (hL : 8 ≤ L) (hu : u ∈ Icc 0 1) :
    1 ≤ β L u ∧ β L u ≤ Real.exp (9 * L) := by
  have hl : 0 ≤ L := by linarith
  have hu0 := hu.1
  unfold β
  exact ⟨Real.one_le_exp (by positivity),Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hu.2 hl])⟩

theorem β_zero (L : ℝ) : β L 0 = Real.exp (8 * L) := by
  rw [β,add_zero,mul_comm]

theorem β_one (L : ℝ) : β L 1 = Real.exp (9 * L) := by
  rw [β,show L * (8+1) = 9*L by ring]

theorem exp_gap (hL : 8 ≤ L) :
    9 * Real.exp (9*L) ≤ Real.exp (10*L) := by
  rw [show 10*L = L + 9*L by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp L])
    (Real.exp_pos _).le

theorem A_bounds (hL : 8 ≤ L) (hr : 0 ≤ r) (hu : u ∈ Icc 0 1) :
    r ≤ A L r u ∧ A L r u ≤ r * Real.exp (10*L) := by
  obtain ⟨hm,hM⟩ := β_bounds hL hu
  exact ⟨le_mul_of_one_le_right hr (by linarith [exp_gap hL]),
    mul_le_mul_of_nonneg_left (by linarith) hr⟩

theorem X_bounds (hL : 8 ≤ L) (hr : 0 ≤ r) (hu : u ∈ Icc 0 1) :
    r ≤ X L r u ∧ X L r u ≤ r * Real.exp (9*L) := by
  obtain ⟨hm,hM⟩ := β_bounds hL hu
  exact ⟨le_mul_of_one_le_right hr hm,mul_le_mul_of_nonneg_left hM hr⟩

theorem observation_gap (hL : 8 ≤ L) (hr : 0 ≤ r) :
    -8 * A L r 1 + 6 * A L r 0 ≤ -r := by
  have h : 1 ≤ 2*Real.exp (10*L) - 8*Real.exp (9*L) + 6*Real.exp (8*L) := by
    linarith [exp_gap hL,Real.one_le_exp (show 0 ≤ 9*L by linarith), Real.exp_pos (8*L)]
  rw [A,A,β_zero,β_one]
  linarith [mul_le_mul_of_nonneg_left h hr]

/-- A time-independent majorant for Xⁿ exp(−q). -/
def bound (L : ℝ) (n : ℕ) := (Nat.factorial n : ℝ) * Real.exp (9*L) ^ n

theorem exp_power_bound (hL : 8 ≤ L) (hr : 0 ≤ r) (hu : u ∈ Icc 0 1)
    {e : ℝ} (he : e ≤ -r) (n : ℕ) :
    Real.exp e * X L r u ^ n ≤ bound L n := by
  have h := Real.pow_div_factorial_le_exp r hr n
  have hf : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h' : Real.exp (-r) * r ^ n ≤ (Nat.factorial n : ℝ) := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ hf).mp h
  obtain ⟨hx,hX⟩ := X_bounds hL hr hu
  calc
    _ ≤ Real.exp (-r) * (r * Real.exp (9*L)) ^ n :=
      mul_le_mul (Real.exp_le_exp.mpr he) (pow_le_pow_left₀ (hr.trans hx) hX n)
        (pow_nonneg (hr.trans hx) n) (Real.exp_pos _).le
    _ ≤ bound L n := by
      rw [mul_pow,← mul_assoc,bound]
      exact mul_le_mul_of_nonneg_right h' (by positivity)

theorem obs_bounds (hL : 8 ≤ L) (hr : 0 ≤ r) (hu : u ∈ Icc 0 1) :
    obsWeight L r u ∈ Icc 0 (bound L 16) :=
  ⟨mul_nonneg (Real.exp_pos _).le (by positivity),
    exp_power_bound hL hr hu (observation_gap hL hr) 16⟩

theorem mass_bounds (hL : 8 ≤ L) (hr : 0 ≤ r) (hu : u ∈ Icc 0 1) :
    massWeight L r u ∈ Icc 0 (bound L 3) :=
  ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg (hr.trans (X_bounds hL hr hu).1) _),
    exp_power_bound hL hr hu (by linarith [(A_bounds hL hr hu).1]) 3⟩

/-- Coefficient of l⁻⁴ in the exponent of the lower bound. -/
def loss (κ L : ℝ) := 2 * (2 * κ * 9 ^ 4) * Real.exp (10*L)

theorem mass_middle (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1)
    (ht : t ∈ Icc (l/3) (2*l/3)) (hu : u ∈ Icc 0 1) :
    Real.exp (-(loss κ L * (l ^ 4)⁻¹)) ≤ massWeight L (q (scale κ l) l t) u := by
  have hin : t ∈ Ioo 0 l := ⟨by linarith [ht.1,hl.1],by linarith [ht.2,hl.1]⟩
  have ho := one_le_q (scale_lower hκ l) hin
  have hr := zero_le_one.trans ho
  have hA := (A_bounds hL hr hu).2.trans
    (mul_le_mul_of_nonneg_right (q_middle hκ hl ht) (Real.exp_pos _).le)
  have hx := ho.trans (X_bounds hL hr hu).1
  unfold massWeight
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hx))
  unfold loss
  linarith

end NavierStokes.Observability
