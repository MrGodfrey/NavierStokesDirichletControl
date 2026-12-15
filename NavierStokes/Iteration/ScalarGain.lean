module

public import NavierStokes.Iteration.Exponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collecting the one-step estimates

Here c is the positive coefficient of h r^q in σ (including the factor
1/2). D is the exponential cost in the definition of the amplitude.
No derivative bound or PDE conclusion is assumed in the arithmetic.
-/

@[expose] public section

open Real

namespace NavierStokes.Iteration

namespace Estimate

theorem radius : Estimate 1 (fun _ r => r) := by simpa using power 1

theorem sqrt {a : ℝ} {f : ℝ → ℝ → ℝ} (hf : Estimate a f) :
    Estimate (a/2) (fun h r => √(f h r)) := by
  obtain ⟨D, hD, H⟩ := hf
  refine ⟨D, hD, fun h r hh hu hr hr' => ⟨Real.sqrt_nonneg _, ?_⟩⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold gain; positivity, (H h r hh hu hr hr').2.trans ?_⟩
  rw [gain, gain, mul_pow, ← rpow_mul_natCast hr.le, show a/2 * ((2 : ℕ) : ℝ) = a by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : 1 ≤ exp (D * (h⁻¹)^4) := one_le_exp (by positivity)
  simpa using pow_le_pow_right₀ this (show 1 ≤ (2 : ℕ) by decide)

theorem mul_coeff {a : ℝ} {f : ℝ → ℝ → ℝ} (hf : Estimate a f) (K : ℝ) :
    Estimate a (fun h r => exp (K * (h⁻¹)^4) * f h r) := by
  simpa only [zero_add] using (coeff K).mul hf

end Estimate

namespace Mode

noncomputable section

def delta (d : Mode) (m : ℕ) (r : ℝ) := r ^ d.alpha m

def sigma (d : Mode) (m N : ℕ) (c h r : ℝ) := c * h * r ^ d.q m N

def amp (d : Mode) (m N : ℕ) (c D h r : ℝ) :=
  exp (D * (h⁻¹)^4) * (if d = spatial then √(r / d.delta m r) else √r) *
    ((d.sigma m N c h r)⁻¹)^N

variable (d : Mode) (m N : ℕ) {c : ℝ} (hc : 0 < c) (D : ℝ)

theorem delta_est (a : ℝ) :
    Estimate (a * d.alpha m) (fun _ r => (d.delta m r)^a) := by
  refine (Estimate.power _).congr ?_
  intro h r _ _ hr _
  rw [mul_comm, Real.rpow_mul hr.le]
  rfl

include hc in
theorem sigma_est : Estimate (d.q m N) (d.sigma m N c) := by
  unfold sigma
  simpa only [zero_add] using
    ((Estimate.const hc.le).mul Estimate.length).mul (Estimate.power (d.q m N))

include hc in
theorem sigma_inv : Estimate (-(d.q m N)) (fun h r => (d.sigma m N c h r)⁻¹) := by
  have H := ((Estimate.const (inv_pos.mpr hc).le).mul Estimate.invLength).mul
    (Estimate.power (-(d.q m N)))
  rw [zero_add, zero_add] at H
  refine H.congr ?_
  intro h r _ _ hr _
  rw [rpow_neg hr.le, sigma, mul_inv, mul_inv]

include hc in
theorem amp_est : Estimate (d.base m N) (d.amp m N c D) := by
  have hS : Estimate (1/2 - (if d = spatial then d.alpha m / 2 else 0))
      (fun _ r => if d = spatial then √(r / d.delta m r) else √r) := by
    by_cases hd : d = spatial
    · simp only [ite_eq_left hd]
      have hh : Estimate (1 - d.alpha m) (fun _ r => r / d.delta m r) := by
        refine (Estimate.power _).congr ?_
        intro h r _ _ hr _
        rw [rpow_sub hr, rpow_one]
        rfl
      rw [← sub_div]
      exact hh.sqrt
    · simp only [ite_eq_right hd, sub_zero]
      exact Estimate.radius.sqrt
  have H := (hS.mul_coeff D).mul ((d.sigma_inv m N hc).pow N)
  rw [mul_neg, ← sub_eq_add_neg, sub_sub] at H
  unfold base
  rw [sub_sub]
  exact H

include hc in
theorem control (j : ℕ) (hj : d.loss j ≤ d.loss m) :
    Estimate d.threshold (fun h r => d.amp m N c D h r * (d.delta m r)^(-(d.loss j))) := by
  apply ((d.amp_est m N hc D).mul (d.delta_est m (-(d.loss j)))).weaken
  linarith only [d.cost m N, mul_le_mul_of_nonneg_right hj (d.alpha_pos m).le]

include hc in
theorem linear_error :
    Estimate (1 + d.p m N)
      (fun h r => d.amp m N c D h r * (d.delta m r)^(2*d.count m)) := by
  have H := (d.amp_est m N hc D).mul (d.delta_est m (2*(d.count m : ℝ)))
  have eq : 2 * (d.count m : ℝ) = ((2*d.count m : ℕ) : ℝ) := by norm_num
  have H' := H.weaken (d.oscillatory m N).le
  simpa only [eq, rpow_natCast] using H'

include hc in
theorem layer_error :
    Estimate (1 + d.p m N)
      (fun h r => (d.amp m N c D h r)^2 * (d.delta m r)^d.layer) := by
  have H := ((d.amp_est m N hc D).pow 2).mul (d.delta_est m d.layer)
  norm_num only [Nat.cast_ofNat] at H
  exact H.weaken (d.quadratic m N).le

include hc in
theorem smoothing_error :
    Estimate (1 + d.p m N)
      (fun h r => r * (if d = normal then √(d.sigma m N c h r) else d.sigma m N c h r)) := by
  refine Estimate.radius.mul ?_
  by_cases hd : d = normal
  · simp only [p, ite_eq_left hd]
    exact (d.sigma_est m N hc).sqrt
  · simp only [p, ite_eq_right hd]
    exact d.sigma_est m N hc

end
end Mode
end NavierStokes.Iteration

namespace NavierStokes.Iteration.Mode

noncomputable section

/-- All terms in `eq:dualbound`, `eq:scalarend`, or `eq:normalend`
before their common D_h multiplier. -/
def endpoint (d : Mode) (m N : ℕ) (c D h r : ℝ) : ℝ :=
  let B := d.amp m N c D h r
  let δ := d.delta m r
  let σ := d.sigma m N c h r
  r * (if d = normal then √σ else σ) + B * δ^(2*d.count m) + B^2 * δ^d.layer +
    match d with
    | plane => B^3
    | spatial => (B * δ^(-(8 : ℝ)))^3
    | normal => 0

/-- Simultaneously majorize the control and solution norm terms.
The last two terms include r from `eq:strongstep` and the smallness
quantity for the normal contraction. -/
def totalCost (d : Mode) (m N : ℕ) (c D h r : ℝ) : ℝ :=
  let B := d.amp m N c D h r
  let δ := d.delta m r
  B * δ^(-d.loss m) + B * δ^(-d.loss 0) + r

variable (d : Mode) (m N : ℕ) {c : ℝ} (hc : 0 < c) (D : ℝ)

include hc in
theorem endpoint_est : Estimate (1 + d.p m N) (d.endpoint m N c D) := by
  unfold endpoint
  apply ((d.smoothing_error m N hc).add (d.linear_error m N hc D) |>.add
    (d.layer_error m N hc D)).add
  cases d with
  | plane =>
    apply ((plane.amp_est m N hc D).pow 3).weaken
    norm_num
    exact (plane.cubic m N).le
  | spatial =>
    have H := (spatial.amp_est m N hc D).mul (spatial.delta_est m (-(8 : ℝ)))
    apply (H.pow 3).weaken
    push_cast
    linarith only [spatial_cubic m N]
  | normal =>
    refine ⟨1, le_rfl, fun h r hh hu hr hr' => ⟨le_rfl, ?_⟩⟩
    unfold gain
    positivity

include hc in
theorem totalCost_est : Estimate (1/8) (d.totalCost m N c D) := by
  unfold totalCost
  apply (((d.control m N hc D m le_rfl).add
    (d.control m N hc D 0 (d.loss_mono m))).weaken d.threshold_ge).add
  exact Estimate.radius.weaken (by norm_num)

include hc in
/-- A common constant for both conclusions of `eq:gain`. The outside
exponential coefficients may be different from the one used in B. -/
theorem collect (K J : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ C' ≥ C, ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 →
      exp (K * (h⁻¹)^4) * d.totalCost m N c D h r ≤ gain C' h r (1/8) ∧
      exp (J * (h⁻¹)^4) * d.endpoint m N c D h r ≤ gain C' h r (1 + d.p m N) := by
  obtain ⟨A, hA, H⟩ := ((d.totalCost_est m N hc D).mul_coeff K).uniform
  obtain ⟨B, _, G⟩ := ((d.endpoint_est m N hc D).mul_coeff J).uniform
  exact ⟨max A B, hA.trans (le_max_left _ _), fun C hC h r hh hu hr hr' =>
    ⟨H C ((le_max_left _ _).trans hC) h r hh hu hr hr',
      G C ((le_max_right _ _).trans hC) h r hh hu hr hr'⟩⟩

end
end NavierStokes.Iteration.Mode

namespace NavierStokes.Iteration.Mode

/-- Enlarge the common coefficient once to enforce the cutoff and
contraction assumptions, with arbitrary positive tolerances. -/
theorem collect_small (d : Mode) (m N : ℕ) {c : ℝ} (hc : 0 < c) (D K J : ℝ)
    {δ₀ ε : ℝ} (hδ : 0 < δ₀) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ C' ≥ C, ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 →
      gain C' h r (1/8) ≤ 1 →
      d.delta m r ≤ δ₀ ∧ d.amp m N c D h r * (d.delta m r)^(-d.loss 0) ≤ ε ∧
      exp (K * (h⁻¹)^4) * d.totalCost m N c D h r ≤ gain C' h r (1/8) ∧
      exp (J * (h⁻¹)^4) * d.endpoint m N c D h r ≤ gain C' h r (1 + d.p m N) := by
  obtain ⟨A, hA, H⟩ := d.collect m N hc D K J
  obtain ⟨B, _, G⟩ := (Estimate.power (d.alpha m)).small (d.alpha_pos m) hδ
  obtain ⟨L, _, F⟩ := (d.control m N hc D 0 (d.loss_mono m)).small
    (lt_of_lt_of_le (by norm_num) d.threshold_ge) hε
  refine ⟨max A (max B L), hA.trans (le_max_left _ _), ?_⟩
  intro C hC h r hh hu hr hr' hg
  obtain ⟨ha, hbl⟩ := max_le_iff.mp hC
  obtain ⟨hb, hl⟩ := max_le_iff.mp hbl
  exact ⟨G C hb h r hh hu hr hr' hg, F C hl h r hh hu hr hr' hg, H C ha h r hh hu hr hr'⟩

end NavierStokes.Iteration.Mode

namespace NavierStokes.Iteration.Mode

theorem admissible (d : Mode) (m N : ℕ) {c h r : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hr : 0 < r) (hr' : r < 1) :
    0 < d.delta m r ∧ d.delta m r < 1 ∧ 0 < d.sigma m N c h r ∧ d.sigma m N c h r < c*h := by
  unfold delta sigma
  exact ⟨rpow_pos_of_pos hr _, rpow_lt_one hr.le hr' (d.alpha_pos m),
    mul_pos (mul_pos hc hh) (rpow_pos_of_pos hr _),
    mul_lt_of_lt_one_right (mul_pos hc hh) (rpow_lt_one hr.le hr' (d.q_pos m N))⟩

/-- The control term as written in `eq:normalsize` uses 2m+1/2.
The combined bound later in the paper uses 2m+5/2. -/
theorem normal_control (m N : ℕ) {c : ℝ} (hc : 0 < c) (D : ℝ) :
    Estimate (1/4) (fun h r => normal.amp m N c D h r *
      (normal.delta m r)^(-(2*(m : ℝ)+1/2))) := by
  apply ((normal.amp_est m N hc D).mul (normal.delta_est m (-(2*(m : ℝ)+1/2)))).weaken
  have H := normal.cost m N
  simp only [loss, threshold] at H
  linarith only [H, normal.alpha_pos m]

end NavierStokes.Iteration.Mode
