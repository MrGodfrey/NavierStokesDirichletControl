module

public import NavierStokes.Remainder.Rate
public import NavierStokes.Remainder.Continuation
public import NavierStokes.Remainder.Mass
public import NavierStokes.Energy.BootstrapBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small forcing and uniformly bounded drift on a fixed time interval -/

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


variable {K M ε : ℝ}

private theorem small_pre (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hd : Dominated i N 1 K) (hab : a ≤ b) (hlen : b-a ≤ T)
    (hw : Evolution i N B a b 0 f w d g)
    (hb : ∀ t ∈ Ioo a b, ∀ v, ‖B t v‖ ≤ M*‖v‖) (hf : ∀ t ∈ Ioo a b, ‖f t‖ ≤ ε)
    (hpre : ∀ t ∈ Ioo a b, ‖w t‖ < 1) :
    ‖w b‖^2 ≤ Real.exp ((2+2*(M+K)^2)*T) * ε^2 := by
  let E := fun t => ‖w t‖^2 + ε^2
  have hk : AbsolutelyContinuousOnInterval (fun _ => ε^2) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have he : AbsolutelyContinuousOnInterval E a b := (hw.form_ac hc hi hab).add hk
  have hA : 0 ≤ 2+2*(M+K)^2 := by positivity
  have ha := Real.sq_sqrt hA
  have hh : ∀ᵐ t ∂timeMeasure a b, HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ Real.sqrt (2+2*(M+K)^2)^2 * E t - 0 := by
    filter_upwards [hw.form_rate hc hi hab,hw.adjoint,hw.equation,ae_restrict_mem measurableSet_Ioo]
      with t hp hq heq ht
    have hr := hd.unscaled (hpre _ ht).le hq heq (hf _ ht) (hb t ht _)
    have hder : HasDerivAt E (2*⟪d t,g t⟫) t := hp.add_const _
    rw [hder.deriv,ha]
    refine ⟨hder,?_⟩
    unfold E
    linarith only [hr,sq_nonneg ‖w t‖,sq_nonneg ((M+K)*ε)]
  have hY := Linear.energy_scalar hab he (G := fun _ => 0)
    continuousOn_const (fun _ _ => le_rfl) hh
  rw [intervalIntegral.integral_zero,add_zero,ha,show E a = ε^2 by simp [E,hw.initial]] at hY
  exact (le_add_of_nonneg_right (sq_nonneg ε)).trans (hY.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hA))
      (sq_nonneg ε)))

theorem small_existence (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Strong.Relative i N) (M T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b ε : ℝ} {B : ℝ → V →L[ℝ] H} {f : ℝ → H},
      0 ≤ ε → C*ε < 1 → a ≤ b → b-a ≤ T → ContinuousOn B (Icc a b) →
      MemLp f 2 (timeMeasure a b) → (∀ t ∈ Ioo a b, ∀ v, ‖B t v‖ ≤ M*‖v‖) →
      (∀ t ∈ Ioo a b, ‖f t‖ ≤ ε) →
      ∃ w d g, Evolution i N B a b 0 f w d g ∧ ∀ t ∈ Icc a b, ‖w t‖ ≤ C*ε := by
  obtain ⟨K,_,hd⟩ := dominated hn zero_lt_one
  let C := Real.sqrt (Real.exp ((2+2*(M+K)^2)*T))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro a b ε B f hε hsmall hab hlen hB hf hb hs
  have hu (t) (ht : t ∈ Icc a b) (w d g) (hw : Evolution i N B a t 0 f w d g)
      (hpre : ∀ s ∈ Ioo a t, ‖w s‖ < 1) : ‖w t‖ ≤ C*ε := by
    have hsub := Ioo_subset_Ioo (le_refl a) ht.2
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,show C^2 = _ from Real.sq_sqrt (Real.exp_pos _).le]
    exact small_pre hc hi hd ht.1 ((sub_le_sub ht.2 (le_refl a)).trans hlen) hw
      (fun _ h => hb _ (hsub h)) (fun _ h => hs _ (hsub h)) hpre
  have hx (t) (ht : t ∈ Icc a b) (w d g) (hw : Evolution i N B a t 0 f w d g) :
      ∀ s ∈ Icc a t, ‖w s‖ < 1 := by
    refine Energy.below_barrier hw.continuous.norm (by simp [hw.initial]) ?_
    intro s hm hp
    exact (hu s ⟨hm.1,hm.2.trans ht.2⟩ w d g (hw.prefix hm) hp).trans_lt hsmall
  obtain ⟨w,d,g,hw⟩ := continue_of_bound hc hi hn hab hB hf
    (show ‖(0:V)‖ ≤ 1 by simp)
    (fun t ht w d g hw => (hx t ht w d g hw t (right_mem_Icc.mpr ht.1)).le)
  have hh := hx b (right_mem_Icc.mpr hab) w d g hw
  exact ⟨w,d,g,hw,fun t ht => hu t ht w d g (hw.prefix ht)
    (fun s hm => hh s ⟨hm.1.le,hm.2.le.trans ht.2⟩)⟩

end NavierStokes.Remainder
