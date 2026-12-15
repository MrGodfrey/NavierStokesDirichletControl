module

public import NavierStokes.Energy.Bootstrap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Modified energy and Stokes estimates

The scale `ρ` absorbs the squared negative Sobolev norm of the residual after
enlarging the constant `C`. Integrating the weighted energy keeps the full
unweighted dissipation. The exponential depends on the length of the interval
and `C`, and is independent of `ρ`. This proves the scalar step of `eq:Efinal`
and `eq:normalenergy` as well as its counterpart for the scalar control.
-/

@[expose] public section

open Set MeasureTheory Real

namespace NavierStokes.Energy

variable {a b s ρ C A B D K : ℝ} {E E' Y Y' : ℝ → ℝ}

/-- `energyFactor C l * ρ` bounds both the modified energy and half the
integrated squared gradient on intervals of length at most `l`. -/
noncomputable def energyFactor (C l : ℝ) : ℝ := l * exp (2 * C * l) * C

theorem energyFactor_nonneg (hC : 0 ≤ C) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ energyFactor C l :=
  mul_nonneg (mul_nonneg hl (exp_pos _).le) hC

/-- The energy estimate, including the integral bound for every prefix. -/
theorem modified_energy (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hsmall : energyFactor C (b - a) * ρ < 1)
    (hE : ContinuousOn E (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt E (E' x) x)
    (he : ∀ x ∈ Icc a b, 0 ≤ E x) (ha : E a = 0)
    (hc : ContinuousOn Y (Icc a b)) (hY : ∀ x ∈ Icc a b, 0 ≤ Y x)
    (hineq : ∀ x ∈ Ioo a b, E' x + Y x / 2 ≤ C * (E x + E x ^ 3 + ρ)) :
    ∀ t ∈ Icc a b, E t + (∫ x in a..t, Y x) / 2 ≤ energyFactor C (b - a) * ρ := by
  let M := exp (2 * C * (b - a))
  have h2 : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
  have hstep : ∀ t ∈ Icc a b, (∀ x ∈ Ioo a t, E x < 1) →
      E t + (∫ x in a..t, Y x) / 2 ≤ energyFactor C (b - a) * ρ := by
    intro t ht hpre
    let w := fun x : ℝ => exp (2 * C * (t - x))
    have hcw : ContinuousOn w (Icc a t) :=
      ((continuousOn_const.sub (continuousOn_id' _)).const_mul (2 * C)).rexp
    have hdw (x : ℝ) : HasDerivAt w (w x * (2 * C * (-1))) x :=
      (((hasDerivAt_id' x).const_sub t).const_mul (2 * C)).exp
    have hct := hc.mono (Icc_subset_Icc le_rfl ht.2)
    have hbound : w t * E t - w a * E a ≤
        ∫ x in a..t, M * C * ρ - (1 / 2) * Y x := by
      refine growth_le_integral (g := fun x => w x * E x)
        (g' := fun x => w x * (2 * C * (-1)) * E x + w x * E' x)
        ht.1 (hcw.mul (hE.mono (Icc_subset_Icc le_rfl ht.2))) ?_
        (continuousOn_const.sub (hct.const_mul (1 / 2))) ?_
      · intro x hx
        exact (hdw x).mul (hd x ⟨hx.1, hx.2.trans_le ht.2⟩)
      · intro x hx
        have hxab : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le ht.2⟩
        have hw : 1 ≤ w x := one_le_exp (mul_nonneg h2 (sub_nonneg.mpr hx.2.le))
        have hwM : w x ≤ M :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hx.1.le) h2)
        exact weighted_growth hC hρ (he x (mem_Icc_of_Ioo hxab)) (hpre x hx).le
          (hY x (mem_Icc_of_Ioo hxab)) hw hwM (hineq x hxab)
    have hwt : w t = 1 := by simp [w]
    rw [hwt, one_mul, ha, mul_zero, sub_zero, intervalIntegral.integral_sub
      intervalIntegrable_const ((hct.intervalIntegrable_of_Icc ht.1).const_mul (1 / 2)),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hbound
    have hm : 0 ≤ M * C * ρ := mul_nonneg (mul_nonneg (exp_pos _).le hC) hρ
    change E t + (∫ x in a..t, Y x) / 2 ≤ (b - a) * M * C * ρ
    linarith only [hbound, mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hm]
  have hbelow : ∀ t ∈ Icc a b, E t < 1 := by
    refine below_barrier hE (ha.trans_lt zero_lt_one) ?_
    intro t ht hpre
    have hm : 0 ≤ ∫ x in a..t, Y x :=
      intervalIntegral.integral_nonneg ht.1 fun x hx => hY x ⟨hx.1, hx.2.trans ht.2⟩
    linarith only [hm, hstep t ht hpre, hsmall]
  intro t ht
  exact hstep t ht fun x hx => hbelow x ⟨hx.1.le, hx.2.le.trans ht.2⟩

/-- Combining the three scalar estimates. The two constants in the conclusions
are uniform in the small parameter and the Galerkin dimension as soon as the
input inequalities have uniform constants. -/
theorem remainder_bounds (has : a ≤ s) (hsb : s < b)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hsmall : energyFactor C (b - a) * ρ < 1)
    (hK : 1 ≤ K) (hlarge : 6 * A * (2 * energyFactor C (b - a)) < K)
    (hscale : ρ * K ^ 2 ≤ 1)
    (hE : ContinuousOn E (Icc a b)) (hdE : ∀ x ∈ Ioo a b, HasDerivAt E (E' x) x)
    (he : ∀ x ∈ Icc a b, 0 ≤ E x) (haE : E a = 0)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (ha : Y a = 0)
    (hen : ∀ x ∈ Ioo a b, E' x + Y x / 2 ≤ C * (E x + E x ^ 3 + ρ))
    (hlocal : ∀ x ∈ Ioo a b, Y' x ≤ A * ((Y x + 1) / ρ + Y x ^ 3))
    (hend : ∀ x ∈ Ioo s b, Y' x ≤ D * (Y x + Y x ^ 3)) :
    (∀ t ∈ Icc a b, E t + (∫ x in a..t, Y x) / 2 ≤ energyFactor C (b - a) * ρ) ∧
    (∀ x ∈ Icc a b, Y x < K) ∧
    Y b ≤ ((1 + (b - s) * D * (1 + K ^ 2)) * (2 * energyFactor C (b - a)) /
      (b - s)) * ρ := by
  have hmod := modified_energy hC hρ.le hsmall hE hdE he haE hc hY hen
  have hb : b ∈ Icc a b := ⟨has.trans hsb.le, le_rfl⟩
  have hm : (∫ x in a..b, Y x) ≤ (2 * energyFactor C (b - a)) * ρ := by
    linarith only [he b hb, hmod b hb]
  have hu := uniform_h1 hρ hA hK hlarge hscale hc hd hY ha hm hlocal
  refine ⟨hmod, hu, terminal_h1 has hsb hD hc ?_ hY ?_ hm hend⟩
  · exact fun x hx => hd x ⟨has.trans_lt hx.1, hx.2⟩
  · exact fun x hx => (hu x ⟨has.trans hx.1.le, hx.2.le⟩).le

end NavierStokes.Energy
