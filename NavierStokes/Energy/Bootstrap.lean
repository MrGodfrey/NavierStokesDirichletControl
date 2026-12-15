module

public import NavierStokes.Energy.BootstrapAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Add
public import NavierStokes.Energy.BootstrapBarrier
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for the Galerkin remainders

In the three stability arguments of the paper, take `ρ = δ²`, `ρ = ε²` and `ρ = δ`,
respectively. The variable `Y` represents the **square** of the spatial gradient norm.
All estimates below are for continuous functions on closed intervals, with the
derivative inequality required only in the interior. They are a priori estimates,
and make no assumption on continuation of the Galerkin solutions past the interval.

The proof uses a different multiplier from the moving-window argument in the paper.
Before a first contact with the barrier `K`, the derivative of `ρ Y²` is at most
`6 A K Y`. The small total integral of `Y` therefore excludes a contact. On a final
interval with bounded coefficients, use the derivative of `(t - s) Y(t)` instead.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Energy

variable {a b s ρ A B K D : ℝ} {Y Y' : ℝ → ℝ}

/-- A real FTC upper estimate with a continuous upper bound on the derivative. -/
theorem growth_le_integral {g g' F : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hF : ContinuousOn F (Icc a b)) (hle : ∀ x ∈ Ioo a b, g' x ≤ F x) :
    g b - g a ≤ ∫ x in a..b, F x :=
  intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc
    (fun x hx => (hd x hx).hasDerivWithinAt) hF.integrableOn_Icc hle

theorem mass_subinterval {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hc : ContinuousOn Y (Icc a b)) (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) :
    (∫ x in u..v, Y x) ≤ ∫ x in a..b, Y x := by
  refine intervalIntegral.integral_mono_interval hau huv hvb ?_
    (hc.intervalIntegrable_of_Icc (hau.trans (huv.trans hvb)))
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ fun x hx => hY x (Ioc_subset_Icc_self hx))

/-- Uniform bound in the Stokes test. The constants `A` and `B` are independent of
the small scale. One may first fix `K = 1 + 6 * A * B` and then impose `ρ ≤ K⁻²`. -/
theorem uniform_h1 (hρ : 0 < ρ) (hA : 0 ≤ A) (hK : 1 ≤ K)
    (hlarge : 6 * A * B < K) (hsmall : ρ * K ^ 2 ≤ 1)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (ha : Y a = 0)
    (hmass : (∫ x in a..b, Y x) ≤ B * ρ)
    (hineq : ∀ x ∈ Ioo a b, Y' x ≤ A * ((Y x + 1) / ρ + Y x ^ 3)) :
    ∀ x ∈ Icc a b, Y x < K := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine below_barrier hc (ha.trans_lt hK0) ?_
  intro t ht hpre
  have hct := hc.mono (Icc_subset_Icc le_rfl ht.2)
  have hsq : ρ * (Y t * Y t) - ρ * (Y a * Y a) ≤
      ∫ x in a..t, 6 * A * K * Y x := by
    refine growth_le_integral (g := fun x => ρ * (Y x * Y x))
      (g' := fun x => ρ * (Y' x * Y x + Y x * Y' x))
      ht.1 ((hct.mul hct).const_mul ρ) ?_ (hct.const_mul (6 * A * K)) ?_
    · intro x hx
      have hx' := hd x ⟨hx.1, hx.2.trans_le ht.2⟩
      exact (hx'.mul hx').const_mul ρ
    · intro x hx
      exact scaled_square_growth hρ hA hK hsmall (hY x ⟨hx.1.le, hx.2.le.trans ht.2⟩)
        (hpre x hx).le (hineq x ⟨hx.1, hx.2.trans_le ht.2⟩)
  rw [ha, mul_zero, mul_zero, sub_zero, intervalIntegral.integral_const_mul] at hsq
  have hm := (mass_subinterval le_rfl ht.1 ht.2 hc hY).trans hmass
  have hlt : ρ * (Y t * Y t) < ρ * (K * K) := by
    calc
      _ ≤ 6 * A * K * (B * ρ) := hsq.trans (mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hA) hK0.le))
      _ = ρ * (6 * A * B * K) := by ring
      _ < ρ * (K * K) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlarge hK0) hρ
  by_contra! htK
  exact hlt.not_ge (mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self hK0.le htK) hρ.le)

/-- A final interval on which the mixed coefficients are bounded gives a squared
endpoint error of order `ρ`. The time `s` is fixed independently of `ρ`. -/
theorem terminal_h1 (has : a ≤ s) (hsb : s < b) (hD : 0 ≤ D)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo s b, HasDerivAt Y (Y' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (hK : ∀ x ∈ Ioo s b, Y x ≤ K)
    (hmass : (∫ x in a..b, Y x) ≤ B * ρ)
    (hineq : ∀ x ∈ Ioo s b, Y' x ≤ D * (Y x + Y x ^ 3)) :
    Y b ≤ ((1 + (b - s) * D * (1 + K ^ 2)) * B / (b - s)) * ρ := by
  let L := 1 + (b - s) * D * (1 + K ^ 2)
  have hbs := sub_pos.mpr hsb
  have hL : 0 ≤ L := add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg hbs.le hD) (add_nonneg zero_le_one (sq_nonneg K)))
  have hcs := hc.mono (Icc_subset_Icc has le_rfl)
  have hlin : (b - s) * Y b - (s - s) * Y s ≤ ∫ x in s..b, L * Y x := by
    refine growth_le_integral (g := fun x => (x - s) * Y x)
      (g' := fun x => 1 * Y x + (x - s) * Y' x) hsb.le
      (((continuousOn_id' _).sub continuousOn_const).mul hcs) ?_ (hcs.const_mul L) ?_
    · intro x hx
      exact ((hasDerivAt_id' x).sub_const s).mul (hd x hx)
    · intro x hx
      have hx0 := hY x ⟨has.trans hx.1.le, hx.2.le⟩
      exact terminal_growth hD hx0 (hK x hx) (sub_nonneg.mpr hx.1.le)
        (sub_le_sub_right hx.2.le s) (hineq x hx)
  rw [sub_self, zero_mul, sub_zero, intervalIntegral.integral_const_mul] at hlin
  have hm := (mass_subinterval has hsb.le le_rfl hc hY).trans hmass
  change Y b ≤ (L * B / (b - s)) * ρ
  rw [div_mul_eq_mul_div, le_div_iff₀ hbs, mul_comm (Y b), mul_assoc L]
  exact hlin.trans (mul_le_mul_of_nonneg_left hm hL)

/-- Integrated Stokes dissipation. Here `Z = c ‖Aw‖²` and `R` bounds the
squared residual in the Stokes test, before replacing it by `1 / ρ`.
In `eq:localH` one can use `R = δ`, giving a bound uniform also in `δ`. -/
theorem stokes_dissipation {Z : ℝ → ℝ} {R : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hsmall : ρ * K ^ 2 ≤ 1)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hZ : ContinuousOn Z (Icc a b))
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (ha : Y a = 0) (hK : ∀ x ∈ Ioo a b, Y x ≤ K)
    (hmass : (∫ x in a..b, Y x) ≤ B * ρ)
    (hineq : ∀ x ∈ Ioo a b, Y' x + Z x ≤ A * (Y x / ρ + Y x ^ 3 + R)) :
    Y b + (∫ x in a..b, Z x) ≤ 2 * A * B + (b - a) * A * R := by
  let L := 2 * A / ρ
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num) hA) hρ.le
  have hbound : Y b - Y a ≤ ∫ x in a..b, L * Y x + A * R - Z x := by
    refine growth_le_integral hab hc hd
      (((hc.const_mul L).add continuousOn_const).sub hZ) ?_
    intro x hx
    have hy := hY x (mem_Icc_of_Ioo hx)
    have hcub : Y x ^ 3 ≤ Y x / ρ := by
      apply (le_div_iff₀ hρ).mpr
      have hsq := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy (hK x hx) 2) hρ.le).trans hsmall
      linarith only [mul_le_mul_of_nonneg_right hsq hy]
    have heq : L * Y x = 2 * A * (Y x / ρ) := by
      dsimp only [L]
      rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [heq]
    linarith only [hineq x hx, mul_le_mul_of_nonneg_left hcub hA]
  have hLY : IntervalIntegrable (fun x => L * Y x) volume a b :=
    (hc.intervalIntegrable_of_Icc hab).const_mul L
  rw [ha, sub_zero, intervalIntegral.integral_sub (hLY.add intervalIntegrable_const)
    (hZ.intervalIntegrable_of_Icc hab), intervalIntegral.integral_add hLY intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hm := mul_le_mul_of_nonneg_left hmass hL
  have hcancel : L * (B * ρ) = 2 * A * B := by
    dsimp only [L]
    rw [mul_comm B, ← mul_assoc, div_mul_cancel₀ _ hρ.ne']
  rw [hcancel] at hm
  linarith only [hbound, hm]

end NavierStokes.Energy
