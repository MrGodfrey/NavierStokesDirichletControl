module

public import NavierStokes.Iteration.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponents in the one-step estimates

The order of choices in `eq:powers`, `eq:scalarparams` and the paragraph
after `eq:normalend` matters. The integration count does not depend on N.
The estimates hold simultaneously for every subsequent choice of N.
-/

@[expose] public section

namespace NavierStokes.Iteration

/-- The three one-step arguments, in the order of the paper. -/
inductive Mode where
  | plane
  | spatial
  | normal
  deriving DecidableEq

namespace Mode

noncomputable section

/-- Use the denominator of α as the number of integrations by parts. -/
def count (d : Mode) (m : ℕ) : ℕ :=
  match d with
  | plane => 8 * (m + 1)
  | spatial => 64 * (9*m + 9)
  | normal => 16 * (m + 2)

def alpha (d : Mode) (m : ℕ) : ℝ := 1 / (d.count m : ℝ)

/-- Exponent of the smoothing length σ. -/
def q (d : Mode) (m N : ℕ) : ℝ := d.alpha m / (16 * (N + 1 : ℝ))

/-- Exponent gained in the final trace. For the normal control, the
smoothing error contains √σ in place of σ. -/
def p (d : Mode) (m N : ℕ) : ℝ :=
  if d = normal then d.q m N / 2 else d.q m N

/-- Exponent of B (or B_*). -/
def base (d : Mode) (m N : ℕ) : ℝ :=
  1/2 - (if d = spatial then d.alpha m / 2 else 0) - N * d.q m N

/-- Highest inverse power of δ in the control cost. -/
def loss (d : Mode) (m : ℕ) : ℝ :=
  match d with
  | plane => 2 * (m + 1 : ℝ)
  | spatial => 9 * (m : ℝ) + 8
  | normal => 2 * (m : ℝ) + 5/2

/-- Exponent of δ multiplying the quadratic error. -/
def layer (d : Mode) : ℝ := if d = spatial then 3/2 else 1/2

def threshold (d : Mode) : ℝ :=
  match d with
  | plane => 1/8
  | spatial => 3/8
  | normal => 1/4

variable (d : Mode) (m N : ℕ)

theorem count_ge : 8 ≤ d.count m := by cases d <;> simp only [count] <;> omega

theorem alpha_pos : 0 < d.alpha m := by
  have : 0 < d.count m := lt_of_lt_of_le (by decide) (d.count_ge m)
  unfold alpha
  positivity

theorem alpha_le : d.alpha m ≤ 1/8 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast d.count_ge m

theorem scale : (d.count m : ℝ) * d.alpha m = 1 := by
  have : 0 < d.count m := lt_of_lt_of_le (by decide) (d.count_ge m)
  unfold alpha
  field_simp

theorem integrations : 1 ≤ 2 * (d.count m : ℝ) * d.alpha m := by
  rw [mul_assoc, scale]
  norm_num

theorem q_pos : 0 < d.q m N := by
  have := d.alpha_pos m
  unfold q
  positivity

theorem q_budget : N * d.q m N + d.q m N = d.alpha m / 16 := by
  unfold q
  field_simp

theorem q_loss : N * d.q m N < d.alpha m / 16 := by
  linarith only [d.q_budget m N, d.q_pos m N]

theorem p_pos : 0 < d.p m N := by
  unfold p
  split <;> linarith only [d.q_pos m N]

theorem p_le_q : d.p m N ≤ d.q m N := by
  unfold p
  split <;> linarith only [d.q_pos m N]

theorem p_small : d.p m N < 1/8 := by
  have h : 0 ≤ (N : ℝ) * d.q m N := mul_nonneg (by positivity) (d.q_pos m N).le
  linarith only [h, d.alpha_le m, d.q_budget m N, d.p_le_q m N]

theorem normal_p : normal.p m N = normal.alpha m / (32 * (N + 1 : ℝ)) := by
  simp only [p, ite_true, q]
  field_simp
  ring

theorem threshold_ge : 1/8 ≤ d.threshold := by cases d <;> norm_num [threshold]

theorem loss_mono : d.loss 0 ≤ d.loss m := by
  cases d <;> norm_num [loss]

theorem loss_nonneg : 0 ≤ d.loss m := by
  refine le_trans ?_ (d.loss_mono m)
  cases d <;> norm_num [loss]

/-- The three different margins in the control and strong estimates. -/
theorem cost : d.threshold < d.base m N - d.loss m * d.alpha m := by
  have h := d.scale m
  have ha := d.alpha_pos m
  have hq := d.q_loss m N
  have hu := d.alpha_le m
  unfold base
  cases d <;> norm_num [threshold, loss, count] at h ⊢ <;> linarith

theorem strong : d.threshold < d.base m N - d.loss 0 * d.alpha m := by
  linarith only [d.cost m N, mul_le_mul_of_nonneg_right (d.loss_mono m) (d.alpha_pos m).le]

theorem base_gt : d.threshold < d.base m N := by
  linarith only [d.cost m N, mul_nonneg (d.loss_nonneg m) (d.alpha_pos m).le]

theorem oscillatory : 1 + d.p m N < d.base m N + 2 * (d.count m : ℝ) * d.alpha m := by
  linarith only [d.integrations m, d.base_gt m N, d.threshold_ge, d.p_small m N]

theorem quadratic : 1 + d.p m N < 2 * d.base m N + d.layer * d.alpha m := by
  have hq := d.q_budget m N
  have hp := d.p_le_q m N
  have hpos := d.q_pos m N
  have ha := d.alpha_pos m
  unfold base layer
  split <;> linarith

theorem cubic : 1 + d.p m N < 3 * d.base m N := by
  have hq := d.q_loss m N
  have ha := d.alpha_le m
  have hp := d.p_small m N
  unfold base
  split <;> linarith

theorem spatial_cubic :
    1 + spatial.p m N < 3 * (spatial.base m N - 8 * spatial.alpha m) := by
  have h := spatial.strong m N
  norm_num [loss, threshold] at h
  linarith only [h, spatial.p_small m N]

end
end Mode

end NavierStokes.Iteration

namespace NavierStokes.Iteration

open Real

/-- Uniform bound by D_h r^a with a single constant for all h,r.
The coefficient is chosen *before* either of these variables. -/
def Estimate (a : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 →
    0 ≤ f h r ∧ f h r ≤ gain C h r a

namespace Estimate

variable {a b : ℝ} {f g : ℝ → ℝ → ℝ}

theorem hcost {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) : 1 ≤ (h⁻¹)^4 :=
  one_le_pow₀ (one_le_inv₀ hh |>.mpr hu)

theorem weaken (hf : Estimate a f) (hba : b ≤ a) : Estimate b f := by
  obtain ⟨C, hC, H⟩ := hf
  refine ⟨C, hC, fun h r hh hu hr hr' => ?_⟩
  obtain ⟨hp, he⟩ := H h r hh hu hr hr'
  exact ⟨hp, he.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr hr'.le hba) (exp_pos _).le)⟩

theorem congr (hf : Estimate a f) (he : ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 →
    f h r = g h r) : Estimate a g := by
  obtain ⟨C, hC, H⟩ := hf
  exact ⟨C, hC, fun h r hh hu hr hr' => he h r hh hu hr hr' ▸ H h r hh hu hr hr'⟩

theorem mul (hf : Estimate a f) (hg : Estimate b g) :
    Estimate (a+b) (fun h r => f h r * g h r) := by
  obtain ⟨C, hC, H⟩ := hf
  obtain ⟨D, hD, J⟩ := hg
  refine ⟨C+D, by linarith, fun h r hh hu hr hr' => ?_⟩
  obtain ⟨hx, hx'⟩ := H h r hh hu hr hr'
  obtain ⟨hy, hy'⟩ := J h r hh hu hr hr'
  refine ⟨mul_nonneg hx hy, (mul_le_mul hx' hy' hy (hx.trans hx')).trans_eq ?_⟩
  unfold gain
  rw [add_mul, exp_add, rpow_add hr]
  ring

theorem add (hf : Estimate a f) (hg : Estimate a g) :
    Estimate a (fun h r => f h r + g h r) := by
  obtain ⟨C, hC, H⟩ := hf
  obtain ⟨D, hD, J⟩ := hg
  refine ⟨C+D+1, by linarith, fun h r hh hu hr hr' => ?_⟩
  obtain ⟨hx, hx'⟩ := H h r hh hu hr hr'
  obtain ⟨hy, hy'⟩ := J h r hh hu hr hr'
  refine ⟨add_nonneg hx hy, (add_le_add hx' hy').trans ?_⟩
  unfold gain
  rw [← add_mul, add_mul (C+D) 1, one_mul, exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hr _).le
  have t := hcost hh hu
  have t₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show C ≤ C+D by linarith) (zero_le_one.trans t))
  have t₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show D ≤ C+D by linarith) (zero_le_one.trans t))
  have t₃ := mul_le_mul_of_nonneg_left (show 2 ≤ exp ((h⁻¹)^4) by
    linarith only [t, add_one_le_exp ((h⁻¹)^4)]) (exp_pos ((C+D)*(h⁻¹)^4)).le
  linarith only [t₁, t₂, t₃]

theorem coeff (C : ℝ) : Estimate 0 (fun h _ => exp (C * (h⁻¹)^4)) := by
  refine ⟨max C 1, le_max_right _ _, fun h r hh hu hr hr' => ⟨(exp_pos _).le, ?_⟩⟩
  rw [gain, rpow_zero, mul_one, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem power (a : ℝ) : Estimate a (fun _ r => r ^ a) := by
  refine ⟨1, le_rfl, fun h r hh hu hr hr' => ⟨by positivity, ?_⟩⟩
  exact le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity))

theorem const {x : ℝ} (hx : 0 ≤ x) : Estimate 0 (fun _ _ => x) := by
  refine ⟨x+1, by linarith, fun h r hh hu hr hr' => ⟨hx, ?_⟩⟩
  rw [gain, rpow_zero, mul_one]
  have ht := mul_le_mul_of_nonneg_left (hcost hh hu) (show 0 ≤ x+1 by linarith)
  linarith only [ht, add_one_le_exp ((x+1)*(h⁻¹)^4)]

theorem invLength : Estimate 0 (fun h _ => h⁻¹) := by
  refine ⟨1, le_rfl, fun h r hh hu hr hr' => ⟨by positivity, ?_⟩⟩
  rw [gain, rpow_zero, mul_one, one_mul]
  have ht : h⁻¹ ≤ (h⁻¹)^4 := by
    simpa using pow_le_pow_right₀ ((one_le_inv₀ hh).mpr hu) (show 1 ≤ (4 : ℕ) by decide)
  linarith only [ht, add_one_le_exp ((h⁻¹)^4)]

theorem length : Estimate 0 (fun h _ => h) := by
  refine ⟨1, le_rfl, fun h r hh hu hr hr' => ⟨hh.le, ?_⟩⟩
  rw [gain, rpow_zero, mul_one]
  exact hu.trans (one_le_exp (by positivity))

theorem pow (hf : Estimate a f) (n : ℕ) :
    Estimate (n*a) (fun h r => f h r ^ n) := by
  induction n with
  | zero => simpa using const (show (0 : ℝ) ≤ 1 by norm_num)
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul hf

end Estimate
end NavierStokes.Iteration

namespace NavierStokes.Iteration.Estimate

open Real

variable {a : ℝ} {f : ℝ → ℝ → ℝ}

/-- Increase a cost constant to make it work for multiple estimates. -/
theorem uniform (hf : Estimate a f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C ≥ B, ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 →
      f h r ≤ gain C h r a := by
  obtain ⟨B, hB, H⟩ := hf
  refine ⟨B, hB, fun C hC h r hh hu hr hr' => (H h r hh hu hr hr').2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (by positivity))) (by positivity)

/-- One smallness hypothesis with exponent 1/8 controls a term of
*any* positive exponent. This includes small powers of δ. -/
theorem small (hf : Estimate a f) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C ≥ B, ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 →
      gain C h r (1/8) ≤ 1 → f h r ≤ ε := by
  obtain ⟨D, hD, H⟩ := (const (inv_pos.mpr hε).le).mul hf
  refine ⟨max 1 (D / (8*a)), le_max_left _ _, fun C hC h r hh hu hr hr' hg => ?_⟩
  have pay := (div_le_iff₀ (show 0 < 8*a by positivity)).mp ((le_max_right _ _).trans hC)
  have hl := mul_le_mul_of_nonneg_right pay (by positivity : 0 ≤ (h⁻¹)^4)
  rw [gain, rpow_def_of_pos hr, ← exp_add, exp_le_one_iff] at hg
  have hs := mul_nonpos_of_nonpos_of_nonneg hg ha.le
  have hbound := (H h r hh hu hr hr').2
  rw [gain, rpow_def_of_pos hr, ← exp_add] at hbound
  have hdiv : ε⁻¹ * f h r ≤ 1 :=
    hbound.trans (exp_le_one_iff.mpr (by linarith only [hs, hl]))
  simpa using (inv_mul_le_iff₀ hε).mp hdiv

end NavierStokes.Iteration.Estimate
