module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A numerical schedule for `lem:sum`

Use n = j + N, h = n⁻² and r = exp (-n¹⁰). The cost exponent is at most n⁹,
and the increment of n¹⁰ is at most 1023 n⁹. Thus n p ≥ 1024 suffices.
Every fixed order eventually meets both restrictions, even when the gain
exponents have no common positive lower bound. The first step is chosen
far enough down the series so there are no exceptional initial steps.
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace NavierStokes.Iteration

/-- Factor in both estimates of `eq:gain`, with exponent `a`. -/
noncomputable def gain (C h r a : ℝ) : ℝ := exp (C * (h⁻¹)^4) * r ^ a

/-- A schedule for time budget `L`. The lengths also bound the strong norm
and the controlled derivatives, which simplifies summation. -/
structure Schedule (L : ℝ) (p C : ℕ → ℝ) where
  h : ℕ → ℝ
  m : ℕ → ℕ
  r : ℕ → ℝ
  length : ∀ j, 0 < h j ∧ h j ≤ 1
  finite : Summable h
  fits : ∑' j, h j < L
  orders : Tendsto m atTop atTop
  radius : ∀ j, 0 < r j ∧ r j < 1
  radius_le : ∀ j, r j ≤ h j
  small : ∀ j, gain (C (m j)) (h j) (r j) (1/8) ≤ h j
  improve : ∀ j, gain (C (m j)) (h j) (r j) (1 + p (m j)) ≤ r (j+1)

private theorem increment {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (x + 1)^(k+1) ≤ x^(k+1) + (2^(k+1) - 1) * x^k := by
  have hx0 : 0 ≤ x := by linarith
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc
      _ = (x+1)^(k+1) * x + (x+1)^(k+1) := by rw [pow_succ _ (k+1), mul_add, mul_one]
      _ ≤ (x^(k+1) + (2^(k+1) - 1) * x^k) * x + (2*x)^(k+1) :=
        add_le_add (mul_le_mul_of_nonneg_right ih hx0)
          (pow_le_pow_left₀ (by positivity) (by linarith) _)
      _ = _ := by rw [mul_pow]; ring

private theorem bounds {x p C : ℝ} (hx : 16 ≤ x) (hC : C ≤ x) (hp : 1024 ≤ x*p) :
    let h := (x^2)⁻¹
    let r := exp (-(x^10))
    (0 < h ∧ h ≤ 1) ∧ (0 < r ∧ r < 1) ∧ r ≤ h ∧
    gain C h r (1/8) ≤ h ∧ gain C h r (1+p) ≤ exp (-((x+1)^10)) := by
  dsimp only [gain]
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have cost : C * ((x^2)⁻¹)⁻¹^4 ≤ x^9 := by
    rw [inv_inv]
    exact (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (x^2)^4)).trans_eq (by ring)
  have budget : 16 * x^9 ≤ x^10 :=
    (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^9)).trans_eq (by ring)
  have decay : exp (-(x^10 / 16)) ≤ (x^2)⁻¹ := by
    rw [exp_neg]
    apply (inv_le_inv₀ (exp_pos _) (by positivity : 0 < x^2)).mpr
    have hpow := pow_le_pow_right₀ hx1 (by decide : 2 ≤ (9 : ℕ))
    linarith only [budget, hpow, add_one_le_exp (x^10 / 16)]
  refine ⟨⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hx1)⟩,
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩, ?_, ?_, ?_⟩
  · refine le_trans ?_ decay
    rw [exp_le_exp]
    linarith only [show 0 ≤ x^10 by positivity]
  · rw [← Real.exp_mul, ← exp_add]
    refine le_trans ?_ decay
    rw [exp_le_exp]
    linarith only [budget, cost]
  · rw [← Real.exp_mul, ← exp_add, exp_le_exp]
    have payment := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ x^9)
    have inc := increment hx1 9
    norm_num at inc
    ring_nf at payment ⊢
    ring_nf at inc cost
    linarith only [inc, payment, cost]

/-- The polynomial schedule works for all positive exponents and arbitrary
cost constants. In particular no uniformity in the derivative order is needed. -/
theorem schedule_exists {L : ℝ} (hL : 0 < L) {p : ℕ → ℝ} (hp : ∀ m, 0 < p m)
    (C : ℕ → ℝ) : Nonempty (Schedule L p C) := by
  classical
  let P := fun (n m : ℕ) => C m ≤ n ∧ 1024 ≤ (n : ℝ) * p m
  have eventual (m : ℕ) : ∀ᶠ n in atTop, P n m := by
    have H : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually (eventually_ge_atTop (C m)),
      H.eventually (eventually_ge_atTop (1024 / p m))] with n h₁ h₂
    exact ⟨h₁, (div_le_iff₀ (hp m)).mp h₂⟩
  let t := fun n : ℕ => ((n : ℝ)^2)⁻¹
  have ht : Summable t := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  have htail : ∀ᶠ n in atTop, ∑' j, t (j+n) < L :=
    (tendsto_sum_nat_add t).eventually (gt_mem_nhds hL)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventual 0)
  obtain ⟨N, hsum, hN, h16⟩ := (htail.and ((eventually_ge_atTop K).and
    (eventually_ge_atTop 16))).exists
  let m := fun j : ℕ => Nat.findGreatest (P (j+N)) (j+N)
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.1 (eventual k)
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop k] with j hj hj'
    exact Nat.le_findGreatest (by omega : k ≤ j+N) (hM (j+N) (by omega))
  have B (j : ℕ) := by
    have hP : P (j+N) (m j) := Nat.findGreatest_spec (Nat.zero_le _) (hK (j+N) (by omega))
    exact bounds (by exact_mod_cast (show 16 ≤ j+N by omega) : 16 ≤ ((j+N : ℕ) : ℝ)) hP.1 hP.2
  refine ⟨⟨fun j => t (j+N), m, fun j => exp (-(((j+N : ℕ) : ℝ)^10)),
    fun j => (B j).1, (summable_nat_add_iff N).mpr ht, hsum, hm,
    fun j => (B j).2.1, fun j => (B j).2.2.1, fun j => (B j).2.2.2.1, ?_⟩⟩
  intro j
  rw [show j+1+N = j+N+1 by omega, Nat.cast_add (j+N) 1, Nat.cast_one]
  exact (B j).2.2.2.2

end NavierStokes.Iteration
