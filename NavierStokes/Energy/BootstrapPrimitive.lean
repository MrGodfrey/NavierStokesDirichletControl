module

public import NavierStokes.Energy.BootstrapIntegrated
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Differential estimates with a primitive of the squared gradient

The Galerkin system may carry an extra real variable `Q`, initialised at zero
with derivative `Y`. In this formulation the elementary mean value theorem
suffices for the three integrated estimates. Differentiability is only needed
in the interior, and the constants need no bound on the Galerkin dimension.
-/

@[expose] public section

open Set

namespace NavierStokes.Energy

variable {a b s A B C D K ρ : ℝ} {E E' Y Y' Q : ℝ → ℝ}

private theorem primitive_lower {m u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hl : ∀ x ∈ Ioo u v, m ≤ Y x) : m * (v - u) ≤ Q v - Q u := by
  rcases huv.eq_or_lt with rfl | h
  · simp
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope Q Y h
    (hq.mono (Icc_subset_Icc hau hvb))
    (fun t ht => hdq t ⟨hau.trans_lt ht.1, ht.2.trans_le hvb⟩)
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hl x hx).trans_eq he)

/-- Growth comparison against a primitive on any subinterval. -/
theorem primitive_upper {g g' : ℝ → ℝ} {L R u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hl : ∀ x ∈ Ioo u v, g' x ≤ L * Y x + R) :
    g v - g u ≤ L * (Q v - Q u) + R * (v - u) := by
  rcases huv.eq_or_lt with rfl | h
  · simp
  have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hau hvb
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun t => g t - L * Q t)
    (fun t => g' t - L * Y t) h
    ((hg.sub (hq.const_mul L)).mono (Icc_subset_Icc hau hvb))
    (fun t ht => (hd t (hsub ht)).sub ((hdq t (hsub ht)).const_mul L))
  have hR : g' x - L * Y x ≤ R := by linarith only [hl x hx]
  have hh := (div_le_iff₀ (sub_pos.mpr h)).mp (he.symm.trans_le hR)
  linarith only [hh]

private theorem primitive_mono (hq : ContinuousOn Q (Icc a b))
    (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x) (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) :
    MonotoneOn Q (Icc a b) := by
  intro u hu v hv huv
  have h := primitive_lower hu.1 huv hv.2 hq hdq
    (fun x hx => hY x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩)
  simpa only [zero_mul, sub_nonneg] using h

theorem modified_energy_primitive {N : ℕ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hN : 2 * C * (b - a) ≤ (N : ℝ) / 2)
    (hsmall : 2 ^ N * (C * (b - a)) * ρ < 1)
    (hc : ContinuousOn E (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt E (E' x) x)
    (he : ∀ x ∈ Icc a b, 0 ≤ E x) (ha : E a = 0)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hqa : Q a = 0) (hY : ∀ x ∈ Icc a b, 0 ≤ Y x)
    (hineq : ∀ x ∈ Ioo a b, E' x + Y x / 2 ≤ C * (E x + E x ^ 3 + ρ)) :
    ∀ t ∈ Icc a b, E t + Q t / 2 ≤ 2 ^ N * (C * (t - a)) * ρ := by
  have hQ := primitive_mono hq hdq hY
  have hQ0 : ∀ x ∈ Icc a b, 0 ≤ Q x :=
    fun x hx => hqa.symm.trans_le (hQ (left_mem_Icc.mpr hab) hx hx.1)
  refine modified_energy_integrated hab hC hρ hN hsmall hc he ha hq hQ0 hqa ?_
  intro u v hau huv hvb m _ hpre
  have hlin : ∀ x ∈ Ioo u v, E' x ≤ (-1 / 2) * Y x + C * (m + m ^ 3 + ρ) := by
    intro x hx
    have hx' := Ioo_subset_Ioo hau hvb hx
    have hpow := pow_le_pow_left₀ (he x (mem_Icc_of_Ioo hx')) (hpre x hx) 3
    have hsum := add_le_add (hpre x hx) hpow
    linarith only [hineq x hx', mul_le_mul_of_nonneg_left hsum hC]
  linarith only [primitive_upper hau huv hvb hc hd hq hdq hlin]

theorem uniform_h1_primitive (hρ : 0 < ρ) (hA : 0 ≤ A) (hK : 1 < K)
    (hlarge : 1 + 3 * A * B < K) (hsmall : ρ * K ^ 2 ≤ 1)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (ha : Y a = 0)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hmass : Q b - Q a ≤ B * ρ)
    (hineq : ∀ x ∈ Ioo a b, Y' x ≤ A * ((Y x + 1) / ρ + Y x ^ 3)) :
    ∀ t ∈ Icc a b, Y t < K := by
  refine uniform_h1_integrated hρ hA hK hlarge hsmall hc ha
    (primitive_mono hq hdq hY) hmass ?_ ?_
  · intro u v hau huv hvb hl
    simpa only [one_mul] using primitive_lower hau huv hvb hq hdq hl
  · intro u v hau huv hvb hpre
    have hlin : ∀ x ∈ Ioo u v, ρ * Y' x ≤ A * (1 + ρ * K ^ 2) * Y x + A := by
      intro x hx
      have hx' := Ioo_subset_Ioo hau hvb hx
      have hy := hY x (mem_Icc_of_Ioo hx')
      have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (hpre x hx) 2) hy
      have h := mul_le_mul_of_nonneg_left (hineq x hx') hρ.le
      rw [mul_left_comm ρ A, mul_add, mul_div_cancel₀ _ hρ.ne'] at h
      linarith only [h, mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hρ.le)]
    have hh := primitive_upper (g' := fun x => ρ * Y' x) hau huv hvb
      (hc.const_mul ρ) (fun x hx => (hd x hx).const_mul ρ) hq hdq hlin
    linarith only [hh]

theorem terminal_h1_primitive (has : a ≤ s) (hsb : s < b) (hD : 0 ≤ D)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (hK : ∀ x ∈ Ioo s b, Y x ≤ K)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hmass : Q b - Q a ≤ B * ρ)
    (hineq : ∀ x ∈ Ioo s b, Y' x ≤ D * (Y x + Y x ^ 3)) :
    Y b ≤ ((1 + (b - s) * D * (1 + K ^ 2)) * B / (b - s)) * ρ := by
  refine terminal_h1_integrated has hsb hD (hc.mono (Icc_subset_Icc has le_rfl))
    (primitive_mono hq hdq hY) hmass ?_ ?_
  · intro m hm
    rw [mul_comm]
    exact primitive_lower has hsb.le le_rfl hq hdq fun x hx => hm x (mem_Icc_of_Ioo hx)
  · intro u hu
    have hlin : ∀ x ∈ Ioo u b, Y' x ≤ D * (1 + K ^ 2) * Y x + 0 := by
      intro x hx
      have hx' : x ∈ Ioo s b := ⟨hu.1.trans_lt hx.1, hx.2⟩
      have hy := hY x ⟨has.trans hx'.1.le, hx'.2.le⟩
      have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (hK x hx') 2) hy
      linarith only [hineq x hx', mul_le_mul_of_nonneg_left hpow hD]
    simpa only [zero_mul, add_zero] using
      primitive_upper (has.trans hu.1) hu.2 le_rfl hc hd hq hdq hlin

end NavierStokes.Energy
