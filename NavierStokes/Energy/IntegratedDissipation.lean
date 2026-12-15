module

public import NavierStokes.Energy.BootstrapAlgebra
public import NavierStokes.Energy.BootstrapPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galerkin energy, gradient and Stokes dissipation on the same interval

Fix the full time budget `T` before choosing the scale. All the bounds hold
on any interval of existence of length at most `T`. Write `Q' = Y` and
`Z' = c ‖Aw‖²`, both with zero initial values. The gradient barrier uses
`ρ r ≤ 1`, while the dissipation estimate retains the actual value of `r`.
In Section 6 this gives the term `(b - a) A δ` uniformly as `δ` decreases.
In Sections 12 and 15 it permits `r = ε⁻²` and `r = δ⁻¹`, respectively.
-/

@[expose] public section

open Set

namespace NavierStokes.Energy

variable {a b s A B C D K T r ρ : ℝ} {E E' Y Y' Q Z Z' : ℝ → ℝ}

/-- Restore the dissipation using the unmodified residual bound. -/
theorem stokes_dissipation_primitive (hab : a ≤ b) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hsmall : ρ * K ^ 2 ≤ 1)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hz : ContinuousOn Z (Icc a b)) (hdz : ∀ x ∈ Ioo a b, HasDerivAt Z (Z' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (ha : Y a = 0) (hza : Z a = 0)
    (hK : ∀ x ∈ Ioo a b, Y x ≤ K)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hmass : Q b - Q a ≤ B * ρ)
    (hineq : ∀ x ∈ Ioo a b, Y' x + Z' x ≤ A * (Y x / ρ + Y x ^ 3 + r)) :
    Y b + Z b ≤ 2 * A * B + (b - a) * A * r := by
  have hlin : ∀ x ∈ Ioo a b, Y' x + Z' x ≤ 2 * A / ρ * Y x + A * r := by
    intro x hx
    have hy := hY x (mem_Icc_of_Ioo hx)
    have hcub : Y x ^ 3 ≤ Y x / ρ := by
      apply (le_div_iff₀ hρ).mpr
      have hsq := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy (hK x hx) 2) hρ.le).trans hsmall
      linarith only [mul_le_mul_of_nonneg_right hsq hy]
    have heq : 2 * A / ρ * Y x = 2 * A * (Y x / ρ) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [heq]
    linarith only [hineq x hx, mul_le_mul_of_nonneg_left hcub hA]
  have h := primitive_upper (g := fun x => Y x + Z x) (g' := fun x => Y' x + Z' x)
    le_rfl hab le_rfl (hc.add hz) (fun x hx => (hd x hx).add (hdz x hx)) hq hdq hlin
  have hm := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 * A / ρ)
  rw [mul_comm B, ← mul_assoc, div_mul_cancel₀ _ hρ.ne'] at hm
  rw [ha, hza] at h
  linarith only [h, hm]

/-- Constant for the modified energy on any prefix of length at most `T`. -/
noncomputable def integratedFactor (C T : ℝ) : ℝ :=
  2 ^ ⌈4 * C * T⌉₊ * (C * T)

/-- The constant for the mass of the squared gradient is twice the energy factor. -/
noncomputable def integratedBarrier (A C T : ℝ) : ℝ :=
  2 + 3 * A * (2 * integratedFactor C T)

/-- A positive threshold determined before the choice of scale and Galerkin dimension. -/
noncomputable def integratedScale (A C T : ℝ) : ℝ :=
  1 / (1 + integratedFactor C T + integratedBarrier A C T ^ 2)

theorem integratedScale_pos (A : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    0 < integratedScale A C T := by
  unfold integratedScale integratedFactor
  positivity

/-- Supply the constants for both the energy and gradient arguments. -/
theorem integrated_constants (hA : 0 ≤ A) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hscale : ρ ≤ integratedScale A C T)
    {l : ℝ} (hl : l ≤ T) :
    2 * C * l ≤ (⌈4 * C * T⌉₊ : ℝ) / 2 ∧
    2 ^ ⌈4 * C * T⌉₊ * (C * l) ≤ integratedFactor C T ∧
    2 ^ ⌈4 * C * T⌉₊ * (C * l) * ρ < 1 ∧
    1 < integratedBarrier A C T ∧
    1 + 3 * A * (2 * integratedFactor C T) < integratedBarrier A C T ∧
    ρ * integratedBarrier A C T ^ 2 ≤ 1 := by
  have hL : 0 ≤ integratedFactor C T := by unfold integratedFactor; positivity
  have hK : 0 ≤ 3 * A * (2 * integratedFactor C T) := by positivity
  have hle : 2 ^ ⌈4 * C * T⌉₊ * (C * l) ≤ integratedFactor C T :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hC) (by positivity)
  have hden : 0 < 1 + integratedFactor C T + integratedBarrier A C T ^ 2 := by positivity
  have hs := (le_div_iff₀ hden).mp hscale
  have hs₁ : 0 ≤ ρ * integratedFactor C T := by positivity
  have hs₂ : 0 ≤ ρ * integratedBarrier A C T ^ 2 := by positivity
  refine ⟨?_, hle, ?_, ?_, ?_, ?_⟩
  · linarith only [Nat.le_ceil (4 * C * T), mul_le_mul_of_nonneg_left hl hC]
  · linarith only [mul_le_mul_of_nonneg_right hle hρ.le, hs, hρ, hs₂]
  · unfold integratedBarrier
    linarith only [hK]
  · unfold integratedBarrier
    linarith
  · linarith only [hs, hs₁, hρ]

/-- Apply the estimates with no free barrier or mass constant. The last
conclusion is conditional on a fixed final interval of bounded coefficients,
so it is not needed for continuation on shorter prefixes. -/
theorem remainder_bounds_primitive
    (hab : a ≤ b) (hT : b - a ≤ T) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hscale : ρ ≤ integratedScale A C T) (hr : ρ * r ≤ 1)
    (he : ContinuousOn E (Icc a b)) (hde : ∀ x ∈ Ioo a b, HasDerivAt E (E' x) x)
    (hE : ∀ x ∈ Icc a b, 0 ≤ E x) (hea : E a = 0)
    (hc : ContinuousOn Y (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Y (Y' x) x)
    (hY : ∀ x ∈ Icc a b, 0 ≤ Y x) (ha : Y a = 0)
    (hq : ContinuousOn Q (Icc a b)) (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (Y x) x)
    (hqa : Q a = 0)
    (hz : ContinuousOn Z (Icc a b)) (hdz : ∀ x ∈ Ioo a b, HasDerivAt Z (Z' x) x)
    (hZ : ∀ x ∈ Ioo a b, 0 ≤ Z' x) (hza : Z a = 0)
    (hen : ∀ x ∈ Ioo a b, E' x + Y x / 2 ≤ C * (E x + E x ^ 3 + ρ))
    (hst : ∀ x ∈ Ioo a b, Y' x + Z' x ≤ A * (Y x / ρ + Y x ^ 3 + r)) :
    let L := integratedFactor C T
    let B := 2 * L
    let K := integratedBarrier A C T
    (∀ t ∈ Icc a b, E t + Q t / 2 ≤ L * ρ ∧ Y t < K ∧
        Y t + Z t ≤ 2 * A * B + (t - a) * A * r) ∧
    (∀ s D : ℝ, a ≤ s → s < b → 0 ≤ D →
      (∀ x ∈ Ioo s b, Y' x ≤ D * (Y x + Y x ^ 3)) →
      Y b ≤ ((1 + (b - s) * D * (1 + K ^ 2)) * B / (b - s)) * ρ) := by
  intro L B K
  have hT0 := (sub_nonneg.mpr hab).trans hT
  obtain ⟨hN, _, hsmall, hK, hlarge, hKρ⟩ := integrated_constants hA hC hT0 hρ hscale hT
  have hw := modified_energy_primitive hab hC hρ.le hN hsmall he hde hE hea hq hdq hqa hY hen
  have henergy (t : ℝ) (ht : t ∈ Icc a b) : E t + Q t / 2 ≤ L * ρ := by
    have hl := (sub_le_sub_right ht.2 a).trans hT
    have hfactor := (integrated_constants hA hC hT0 hρ hscale hl).2.1
    exact (hw t ht).trans (mul_le_mul_of_nonneg_right hfactor hρ.le)
  have hmass (t : ℝ) (ht : t ∈ Icc a b) : Q t - Q a ≤ B * ρ := by
    dsimp only [B]
    rw [hqa]
    linarith only [henergy t ht, hE t ht]
  have hb := right_mem_Icc.mpr hab
  have hu := uniform_h1_primitive hρ hA hK hlarge hKρ hc hd hY ha hq hdq (hmass b hb)
    (fun x hx => stokes_growth hρ hA (hZ x hx) hr (hst x hx))
  constructor
  · intro t ht
    refine ⟨henergy t ht, hu t ht, ?_⟩
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have sub' : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
    exact stokes_dissipation_primitive ht.1 hρ hA hKρ
      (hc.mono sub) (fun x hx => hd x (sub' hx))
      (hz.mono sub) (fun x hx => hdz x (sub' hx))
      (fun x hx => hY x (sub hx)) ha hza
      (fun x hx => (hu x (sub (mem_Icc_of_Ioo hx))).le)
      (hq.mono sub) (fun x hx => hdq x (sub' hx))
      (hmass t ht) (fun x hx => hst x (sub' hx))
  · intro s D has hsb hD hend
    exact terminal_h1_primitive has hsb hD hc hd hY
      (fun x hx => (hu x ⟨has.trans hx.1.le, hx.2.le⟩).le)
      hq hdq (hmass b hb) hend

end NavierStokes.Energy
