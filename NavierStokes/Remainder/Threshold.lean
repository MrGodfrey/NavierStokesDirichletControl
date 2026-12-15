module

public import NavierStokes.Remainder.Control
public import NavierStokes.Remainder.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform continuation constants for both families of rapidly varying drifts -/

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


def cap (C T : ℝ) := (1 + 2*(C+1)^2) * (2*massFactor C T) + 2*C^2 + 1

theorem cap_gt (C T : ℝ) : 1 < cap C T := by
  unfold cap
  have := massFactor_pos C T
  exact lt_add_of_pos_left _ (by positivity)

structure FastScale (C T K δ : ℝ) : Prop where
  pos : 0 < δ
  one : δ ≤ 1
  correction : δ*C ≤ 1/4
  nonlinear : δ*K ≤ 1
  threshold : (2*C^2)^2 * (4*massFactor C T*δ^2) < (1/8)^2

theorem scale_exists (C T K : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → FastScale C T K δ := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 := gt_mem_nhds zero_lt_one
  have h₂ : ∀ᶠ δ : ℝ in 𝓝 0, δ*C < 1/4 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by norm_num)
  have h₃ : ∀ᶠ δ : ℝ in 𝓝 0, δ*K < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by norm_num)
  have hc : Continuous (fun δ => (2*C^2)^2 * (4*massFactor C T*δ^2)) :=
    continuous_const.mul (continuous_const.mul (continuous_id.pow 2))
  have h₄ : ∀ᶠ δ : ℝ in 𝓝 0, (2*C^2)^2 * (4*massFactor C T*δ^2) < (1/8)^2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and (h₃.and h₄)))
  refine ⟨ε,hε,fun δ hδ hle => ?_⟩
  have hh := h (show δ ∈ Metric.ball (0:ℝ) ε by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ])
  exact ⟨hδ,hh.1.le,hh.2.1.le,hh.2.2.1.le,hh.2.2.2⟩

variable {K : ℝ}

theorem FastBounds.integrated (h : FastBounds i B f P a b δ C)
    (hn : Conservative i N C) (hC : 0 ≤ C) (hδ : FastScale C T K δ)
    (hab : a ≤ b) (hlen : b-a ≤ T) (hw : Evolution i N B a b 0 f w d g) :
    (∫ t in a..b, ‖w t‖^2) ≤ 2*massFactor C T * δ^2 := by
  have hm := h.mass hn hC hδ.pos hδ.one hδ.correction hab hlen hw hδ.threshold
  linarith only [hm,sq_nonneg ‖i (w b)‖]

theorem FastBounds.uniform (h : FastBounds i B f P a b δ C)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Conservative i N C) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hd : Dominated i N (cap C T) K) (hδ : FastScale C T K δ)
    (hlen : b-a ≤ T) (hw : Evolution i N B a b 0 f w d g) :
    ∀ t ∈ Icc a b, ‖w t‖ < cap C T := by
  have hx := cap_gt C T
  have hh : 0 < cap C T := zero_lt_one.trans hx
  refine Energy.below_barrier hw.continuous.norm (by rwa [hw.initial,norm_zero]) ?_
  intro t ht hpre
  have hp := h.restrict le_rfl ht.1 ht.2
  have hs := hw.prefix ht
  have hm := hp.integrated hn hC hδ ht.1 ((sub_le_sub ht.2 (le_refl a)).trans hlen) hs
  have hf := hd.fast hp hδ.pos hC hK hδ.nonlinear hc hi ht.1 hs hpre
  have hlt : ‖w t‖^2 < cap C T := by
    apply (mul_lt_mul_iff_right₀ (show 0 < δ^2 from sq_pos_of_pos hδ.pos)).mp
    unfold cap
    linarith only [hf,mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 + 2*(C+1)^2 by positivity),
      sq_pos_of_pos hδ.pos]
  exact (sq_lt_sq₀ (norm_nonneg _) hh.le).mp (hlt.trans_le (le_self_pow₀ hx.le (by decide)))

end NavierStokes.Remainder
