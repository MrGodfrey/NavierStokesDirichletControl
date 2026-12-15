module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Continuous barriers and stability of a strong segment

The increment estimate uses only the continuous primitive of a nonnegative
coefficient. In particular the coefficient need not be bounded in time.
Cutting when the primitive increases by half a unit gives a factor of two per
piece. This is sufficient for the perturbation argument at the end of Section 7.
-/

@[expose] public section

open Set

namespace NavierStokes.Energy

variable {a b K : ℝ} {Y P F : ℝ → ℝ}

/-- Continuation by exclusion of the first contact on a closed interval. -/
theorem below_barrier (hc : ContinuousOn Y (Icc a b)) (ha : Y a < K)
    (step : ∀ t ∈ Icc a b, (∀ x ∈ Ioo a t, Y x < K) → Y t < K) :
    ∀ x ∈ Icc a b, Y x < K := by
  intro x hx
  by_contra! h
  have hit : ∀ u ∈ Icc a b, K ≤ Y u → ∃ v ∈ Icc a u, Y v = K := by
    intro u hu huK
    exact intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc le_rfl hu.2)) ⟨ha.le, huK⟩
  obtain ⟨v, hv, hvK⟩ := hit x hx h
  have hcomp : IsCompact (Icc a b ∩ Y ⁻¹' {K}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht⟩ := hcomp.exists_isLeast ⟨v, ⟨hv.1, hv.2.trans hx.2⟩, hvK⟩
  have htK : Y t = K := ht.1.2
  refine (step t ht.1.1 ?_).ne htK
  intro u hu
  by_contra! huK
  have hub := hu.2.le.trans ht.1.1.2
  obtain ⟨w, hw, hwK⟩ := hit u ⟨hu.1.le, hub⟩ huK
  have htw : t ≤ w := ht.2 ⟨⟨hw.1, hw.2.trans hub⟩, hwK⟩
  exact hu.2.not_ge (htw.trans hw.2)

/-- Grönwall bound with a barrier. Take `Y = ‖∇w‖²`, `K = 1`, and take
`P` and `F` to be primitives of `C (2 + ‖U‖²_H²)` and `C ‖f - g‖²`.
The step condition follows by integrating the Stokes inequality where
`Y < 1` and `Y ≤ m`. This works with a nonzero initial perturbation as
well as with a force perturbation. -/
theorem stability_by_increments {N : ℕ}
    (hab : a ≤ b) (hc : ContinuousOn Y (Icc a b)) (hY : ∀ x ∈ Icc a b, 0 ≤ Y x)
    (hp : ContinuousOn P (Icc a b)) (hP : MonotoneOn P (Icc a b))
    (hF : MonotoneOn F (Icc a b)) (hN : P b - P a ≤ (N : ℝ) / 2)
    (hsmall : 2 ^ N * (Y a + (F b - F a)) < K)
    (step : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ m : ℝ, 0 ≤ m →
      (∀ x ∈ Ioo u v, Y x < K) → (∀ x ∈ Ioo u v, Y x ≤ m) →
      Y v ≤ Y u + (P v - P u) * m + (F v - F u)) :
    ∀ t ∈ Icc a b, Y t ≤ 2 ^ N * (Y a + (F t - F a)) ∧ Y t < K := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hpow (n : ℕ) : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have ha' : Y a < K := by
    have h0 := hY a ha
    have h1 := sub_nonneg.mpr (hF ha hb hab)
    linarith only [hsmall, h1, mul_le_mul_of_nonneg_right (hpow N) (add_nonneg h0 h1)]
  have aux : ∀ n : ℕ, ∀ t ∈ Icc a b, (∀ x ∈ Ioo a t, Y x < K) →
      P t - P a ≤ (n : ℝ) / 2 → Y t ≤ 2 ^ n * (Y a + (F t - F a)) := by
    intro n
    induction n with
    | zero =>
      intro t ht hpre hpt
      have hp0 : P t - P a = 0 := by
        rw [Nat.cast_zero] at hpt
        linarith only [hpt, hP ha ht ht.1]
      obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
        (hc.mono (Icc_subset_Icc le_rfl ht.2))
      have hq0 := hY q ⟨hq.1, hq.2.trans ht.2⟩
      have h := step a t le_rfl ht.1 ht.2 (Y q) hq0 hpre
        fun x hx => hmax (mem_Icc_of_Ioo hx)
      simpa only [pow_zero, one_mul, hp0, zero_mul, add_zero] using h
    | succ n ih =>
      intro t ht hpre hpt
      have cut : ∃ s ∈ Icc a t, P s - P a ≤ (n : ℝ) / 2 ∧ P t - P s ≤ 1 / 2 := by
        by_cases h : P t - P a ≤ (n : ℝ) / 2
        · exact ⟨t, right_mem_Icc.mpr ht.1, h, by linarith⟩
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hm : P a + (n : ℝ) / 2 ∈ Icc (P a) (P t) :=
          ⟨by linarith only [hn], by linarith only [h]⟩
        obtain ⟨s, hs, he⟩ :=
          intermediate_value_Icc ht.1 (hp.mono (Icc_subset_Icc le_rfl ht.2)) hm
        rw [Nat.cast_succ] at hpt
        exact ⟨s, hs, by linarith only [he], by linarith only [he, hpt]⟩
      obtain ⟨s, hs, hsP, hst⟩ := cut
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hy := ih s hs' (fun x hx => hpre x ⟨hx.1, hx.2.trans_le hs.2⟩) hsP
      obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.2)
        (hc.mono (Icc_subset_Icc hs.1 ht.2))
      have hq' : q ∈ Icc a b := ⟨hs.1.trans hq.1, hq.2.trans ht.2⟩
      have hq0 := hY q hq'
      have h := step s q hs.1 hq.1 hq'.2 (Y q) hq0
        (fun x hx => hpre x ⟨hs.1.trans_lt hx.1, hx.2.trans_le hq.2⟩)
        (fun x hx => hmax ⟨hx.1.le, hx.2.le.trans hq.2⟩)
      have hPq : P q - P s ≤ 1 / 2 := by linarith only [hP hq' ht hq.2, hst]
      have hFst := sub_nonneg.mpr (hF hs' ht hs.2)
      have hm : Y t ≤ Y q := hmax (right_mem_Icc.mpr hs.2)
      rw [pow_succ]
      linarith only [hm, h, hy, mul_le_mul_of_nonneg_right hPq hq0,
        hF hq' ht hq.2, mul_le_mul_of_nonneg_right (hpow n) hFst]
  have hfit (t : ℝ) (ht : t ∈ Icc a b) : P t - P a ≤ (N : ℝ) / 2 :=
    (sub_le_sub_right (hP ht hb ht.2) _).trans hN
  have hbar : ∀ t ∈ Icc a b, Y t < K := by
    refine below_barrier hc ha' ?_
    intro t ht hpre
    exact (aux N t ht hpre (hfit t ht)).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (add_le_add_right (sub_le_sub_right (hF ht hb ht.2) _) _)
        (zero_le_one.trans (hpow N))) hsmall)
  intro t ht
  exact ⟨aux N t ht (fun x hx => hbar x ⟨hx.1.le, hx.2.le.trans ht.2⟩)
    (hfit t ht), hbar t ht⟩

end NavierStokes.Energy
