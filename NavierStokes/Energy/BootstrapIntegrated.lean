module

public import NavierStokes.Energy.BootstrapBarrier
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated forms of the remainder estimates

Write `Q(t) = ∫ x in a..t, Y x`. The hypotheses use only interval inequalities,
so they can also be used in the presence of merely integrable time derivatives.
The differential versions in `Bootstrap` use a separate square-multiplier proof.
Here we integrate the original inequality between the last visit to `1` and the
first visit to `K`. On such an interval its length is bounded by the increase of
`Q`. There is consequently no need for a lower bound on the lifespan or for
time averaging on a moving window.
-/

@[expose] public section

open Set

namespace NavierStokes.Energy

variable {a b s C A B D K ρ : ℝ} {E Y Q : ℝ → ℝ}

/-- The unweighted interval form of the modified energy inequality suffices.
The cutoff `N` depends only on `C` and the total time, independently of `ρ`. -/
theorem modified_energy_integrated {N : ℕ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hN : 2 * C * (b - a) ≤ (N : ℝ) / 2)
    (hsmall : 2 ^ N * (C * (b - a)) * ρ < 1)
    (hc : ContinuousOn E (Icc a b)) (he : ∀ x ∈ Icc a b, 0 ≤ E x) (ha : E a = 0)
    (hq : ContinuousOn Q (Icc a b)) (hQ : ∀ x ∈ Icc a b, 0 ≤ Q x) (hqa : Q a = 0)
    (step : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ m : ℝ, 0 ≤ m →
      (∀ x ∈ Ioo u v, E x ≤ m) →
      E v - E u + (Q v - Q u) / 2 ≤ C * (m + m ^ 3 + ρ) * (v - u)) :
    ∀ t ∈ Icc a b, E t + Q t / 2 ≤ 2 ^ N * (C * (t - a)) * ρ := by
  let Z := fun x => E x + (1 / 2) * Q x
  let P := fun x : ℝ => 2 * C * x
  let F := fun x : ℝ => C * ρ * x
  have hZ : ContinuousOn Z (Icc a b) := hc.add (hq.const_mul (1 / 2))
  have hZ0 : ∀ x ∈ Icc a b, 0 ≤ Z x := fun x hx =>
    add_nonneg (he x hx) (mul_nonneg (by norm_num) (hQ x hx))
  have hZa : Z a = 0 := by simp [Z, ha, hqa]
  have hp : ContinuousOn P (Icc a b) := (continuousOn_id' _).const_mul _
  have hP : MonotoneOn P (Icc a b) := fun _ _ _ _ h =>
    mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hC)
  have hF : MonotoneOn F (Icc a b) := fun _ _ _ _ h =>
    mul_le_mul_of_nonneg_left h (mul_nonneg hC hρ)
  have hP' : P b - P a ≤ (N : ℝ) / 2 := by
    dsimp only [P]
    rwa [← mul_sub]
  have hF' : 2 ^ N * (Z a + (F b - F a)) < 1 := by
    rw [hZa]
    dsimp only [F]
    linarith only [hsmall]
  have hstep : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ m : ℝ, 0 ≤ m →
      (∀ x ∈ Ioo u v, Z x < 1) → (∀ x ∈ Ioo u v, Z x ≤ m) →
      Z v ≤ Z u + (P v - P u) * m + (F v - F u) := by
    intro u v hau huv hvb m hm hpre hmax
    let k := min m 1
    have hk : 0 ≤ k := le_min hm zero_le_one
    have hk1 : k ≤ 1 := min_le_right _ _
    have hkm : k ≤ m := min_le_left _ _
    have hk3 : k ^ 3 ≤ k := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk1 2) hk]
    have hle : ∀ x ∈ Ioo u v, E x ≤ k := by
      intro x hx
      have hEZ : E x ≤ Z x := le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (hQ x ⟨hau.trans hx.1.le, hx.2.le.trans hvb⟩))
      exact hEZ.trans (le_min (hmax x hx) (hpre x hx).le)
    have hcoeff : k + k ^ 3 + ρ ≤ 2 * m + ρ := by linarith only [hkm, hk3]
    have hh := (step u v hau huv hvb k hk hle).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hC) (sub_nonneg.mpr huv))
    dsimp only [Z, P, F]
    linarith only [hh]
  intro t ht
  have h := (stability_by_increments hab hZ hZ0 hp hP hF hP' hF' hstep t ht).1
  rw [hZa] at h
  dsimp only [Z, F] at h
  linarith only [h]

/-- Integrating the original Stokes estimate with a constant upper bound
on `Y²` suffices. No Leibniz rule for the square of an energy is needed. -/
theorem uniform_h1_integrated (hρ : 0 < ρ) (hA : 0 ≤ A) (hK : 1 < K)
    (hlarge : 1 + 3 * A * B < K) (hsmall : ρ * K ^ 2 ≤ 1)
    (hc : ContinuousOn Y (Icc a b)) (ha : Y a = 0)
    (hQ : MonotoneOn Q (Icc a b)) (hmass : Q b - Q a ≤ B * ρ)
    (havg : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Ioo u v, 1 ≤ Y x) →
      v - u ≤ Q v - Q u)
    (step : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Ioo u v, Y x ≤ K) →
      ρ * (Y v - Y u) ≤ A * (Q v - Q u + (v - u) + ρ * K ^ 2 * (Q v - Q u))) :
    ∀ t ∈ Icc a b, Y t < K := by
  refine below_barrier hc (ha.trans_lt (zero_lt_one.trans hK)) ?_
  intro t ht hpre
  by_contra! hhit
  have hct := hc.mono (Icc_subset_Icc le_rfl ht.2)
  have hcomp : IsCompact (Icc a t ∩ Y ⁻¹' {1}) :=
    isCompact_Icc.of_isClosed_subset
      (hct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have h1 : (1 : ℝ) ∈ Icc (Y a) (Y t) := ⟨ha.trans_le zero_le_one, hK.le.trans hhit⟩
  obtain ⟨w, hw, hw1⟩ := intermediate_value_Icc ht.1 hct h1
  obtain ⟨u, hu⟩ := hcomp.exists_isGreatest ⟨w, hw, hw1⟩
  have hu1 : Y u = 1 := hu.1.2
  have hau := hu.1.1.1
  have hut := hu.1.1.2
  have hlow : ∀ x ∈ Ioo u t, 1 ≤ Y x := by
    intro x hx
    by_contra! hx1
    have hxt := hct.mono (Icc_subset_Icc (hau.trans hx.1.le) le_rfl)
    obtain ⟨v, hv, hv1⟩ := intermediate_value_Icc hx.2.le hxt
      (show (1 : ℝ) ∈ Icc (Y x) (Y t) from ⟨hx1.le, h1.2⟩)
    have hvu : v ≤ u := hu.2 ⟨⟨hau.trans (hx.1.le.trans hv.1), hv.2⟩, hv1⟩
    exact hx.1.not_ge (hv.1.trans hvu)
  have hu' : u ∈ Icc a b := ⟨hau, hut.trans ht.2⟩
  have hm : Q t - Q u ≤ B * ρ :=
    (sub_le_sub (hQ ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2)
      (hQ (left_mem_Icc.mpr (ht.1.trans ht.2)) hu' hau)).trans hmass
  have htime := havg u t hau hut ht.2 hlow
  have hs := mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr (hQ hu' ht hut))
  have hbound := step u t hau hut ht.2 fun x hx =>
    (hpre x ⟨hau.trans_lt hx.1, hx.2⟩).le
  have hcoeff : Q t - Q u + (t - u) + ρ * K ^ 2 * (Q t - Q u) ≤ 3 * B * ρ := by
    linarith only [hm, htime, hs]
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hcoeff hA)
  rw [hu1] at hh
  linarith only [hh, mul_lt_mul_of_pos_left (hlarge.trans_le hhit) hρ]

/-- Terminal control from an integrated estimate. Minimise over the entire
last interval and use its length, which is independent of the small scale. -/
theorem terminal_h1_integrated (has : a ≤ s) (hsb : s < b) (hD : 0 ≤ D)
    (hc : ContinuousOn Y (Icc s b)) (hQ : MonotoneOn Q (Icc a b))
    (hmass : Q b - Q a ≤ B * ρ)
    (havg : ∀ m : ℝ, (∀ x ∈ Icc s b, m ≤ Y x) → (b - s) * m ≤ Q b - Q s)
    (step : ∀ u ∈ Icc s b, Y b - Y u ≤ D * (1 + K ^ 2) * (Q b - Q u)) :
    Y b ≤ ((1 + (b - s) * D * (1 + K ^ 2)) * B / (b - s)) * ρ := by
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsb.le) hc
  have ha := left_mem_Icc.mpr (has.trans hsb.le)
  have hm (x : ℝ) (hx : x ∈ Icc s b) : Q b - Q x ≤ B * ρ :=
    (sub_le_sub_left (hQ ha ⟨has.trans hx.1, hx.2⟩ (has.trans hx.1)) _).trans hmass
  have hl := (havg (Y u) hmin).trans (hm s (left_mem_Icc.mpr hsb.le))
  have hi := (step u hu).trans (mul_le_mul_of_nonneg_left (hm u hu)
    (mul_nonneg hD (add_nonneg zero_le_one (sq_nonneg _))))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hsb)]
  linarith only [hl, mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hsb.le)]

end NavierStokes.Energy
