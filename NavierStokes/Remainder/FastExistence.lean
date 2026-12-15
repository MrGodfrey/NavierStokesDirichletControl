module

public import NavierStokes.Remainder.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence up to the final time and recovery of the strong error

The bounds are uniform over all intervals of the prescribed maximum
length. The size of the final interval and the drift there need only be
specified after the solution has been constructed. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


theorem fast_existence (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Strong.Relative i N) (hC : 0 ≤ C) (hq : Conservative i N C) (T : ℝ) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧
    ∀ {a b δ : ℝ} {B : ℝ → V →L[ℝ] H} {f : ℝ → H} {P : ℝ → H →L[ℝ] H},
    0 < δ → δ < ε → a ≤ b → b-a ≤ T → ContinuousOn B (Icc a b) → MemLp f 2 (timeMeasure a b) →
    FastBounds i B f P a b δ C →
      ∃ w d g, Evolution i N B a b 0 f w d g ∧
        (∀ t ∈ Icc a b, ‖w t‖ < cap C T ∧ ‖i (w t)‖^2 ≤ 4*massFactor C T*δ^2) ∧
        (∫ t in a..b, ‖w t‖^2) ≤ 2*massFactor C T*δ^2 ∧
        ∀ s M, a ≤ s → s < b → (∀ t ∈ Ioo s b, f t = 0) →
          (∀ t ∈ Ioo s b, ∀ v, ‖B t v‖ ≤ M * ‖v‖) →
          (b-s)*‖w b‖^2 ≤ (1+(b-s)*(2*(M+K)^2)) * (2*massFactor C T) * δ^2 := by
  have hr := zero_lt_one.trans (cap_gt C T)
  obtain ⟨K,hK,hd⟩ := dominated hn hr
  obtain ⟨ε,hε,hscale⟩ := scale_exists C T K
  refine ⟨K,ε,hK,hε,?_⟩
  intro a b δ B f P hδ hle hab hlen hB hf h
  have hs := hscale _ hδ hle
  have he : ∀ t ∈ Icc a b, ∀ w d g, Evolution i N B a t 0 f w d g → ‖w t‖ ≤ cap C T := by
    intro t ht w d g hw
    have hp := (h.restrict le_rfl ht.1 ht.2).uniform hc hi hq hC hK hd hs
      ((sub_le_sub ht.2 (le_refl a)).trans hlen) hw
    exact (hp t (right_mem_Icc.mpr ht.1)).le
  obtain ⟨w,d,g,hw⟩ := continue_of_bound hc hi hn hab hB hf
    ((norm_zero : ‖(0:V)‖ = 0).le.trans hr.le) he
  have hu := h.uniform hc hi hq hC hK hd hs hlen hw
  have hm := h.integrated hq hC hs hab hlen hw
  refine ⟨w,d,g,hw,fun t ht => ⟨hu t ht,?_⟩,hm,fun s M has hsb hz hb => ?_⟩
  · have hx := (h.restrict le_rfl ht.1 ht.2).mass hq hC hδ hs.one hs.correction ht.1
      ((sub_le_sub ht.2 (le_refl a)).trans hlen) (hw.prefix ht) hs.threshold
    have hy := intervalIntegral.integral_nonneg (μ := volume) ht.1 (f := fun t => ‖w t‖^2)
      (fun _ _ => sq_nonneg _)
    linarith only [hx,hy]
  · have hρ := sub_pos.mpr hsb
    refine (hd.terminal hc hi has hsb hw
      (fun _ ht => (hu _ (Ioo_subset_Icc_self ht)).le) hz hb).trans ?_
    rw [mul_assoc _ (2*massFactor C T)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

end NavierStokes.Remainder
