module

public import NavierStokes.Layers.CollarFromField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Integrable exponential envelopes and estimates for primitives -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes.Layers

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ → E → G} {z c : ℝ}

theorem exp_tail (hc : 0 < c) (z : ℝ) :
    IntegrableOn (fun s => Real.exp (-c*s)) (Ioi z) ∧
      (∫ s in Ioi z, Real.exp (-c*s)) = Real.exp (-c*z)/c := by
  let g := fun s => Real.exp (-c*s)/(-c)
  have hd (s : ℝ) (_ : s ∈ Ici z) : HasDerivAt g (Real.exp (-c*s)) s := by
    have h := ((hasDerivAt_id' s).const_mul (-c)).exp.div_const (-c)
    have he : Real.exp (-c*s) * (-c*1) / (-c) = Real.exp (-c*s) := by
      rw [mul_one,mul_div_cancel_right₀ _ (neg_ne_zero.mpr hc.ne')]
    rw [he] at h
    exact h
  have ht : Tendsto g atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).div_const (-c)
    simpa [Function.comp_def,g] using h
  have hp (s : ℝ) (_ : s ∈ Ioi z) := (Real.exp_pos (-c*s)).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  simp [g,div_neg]

structure ExponentialProfile (F : ℝ → E → G) (c : ℝ) : Prop where
  positive : 0 < c
  smooth : ContDiff ℝ ∞ F.uncurry
  bound : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → ∀ x,
    ‖iteratedFDeriv ℝ n F.uncurry (s,x)‖ ≤ M * Real.exp (-c*s)

theorem ExponentialProfile.dominated (h : ExponentialProfile F c) : DominatedProfile F := by
  refine ⟨h.smooth,?_⟩
  intro n
  obtain ⟨M,_,hb⟩ := h.bound n
  exact ⟨_,(exp_tail h.positive 0).1.const_mul M,fun s hs => hb s hs.le⟩

theorem primitive_bound (h : DominatedProfile F) (hc : 0 < c) {M : ℝ} (hz : 0 ≤ z) (x : E)
    (hb : ∀ s, 0 ≤ s → ‖F s x‖ ≤ M * Real.exp (-c*s)) :
    ‖primitiveAtTop F z x‖ ≤ (M/c) * Real.exp (-c*z) := by
  rw [h.primitive_eq hz]
  have hh := (exp_tail hc z).1.const_mul M
  have he : (∫ s in Ioi z, M * Real.exp (-c*s)) = M/c * Real.exp (-c*z) := by
    rw [integral_const_mul,(exp_tail hc z).2]; ring
  rw [← he]
  exact norm_integral_le_of_norm_le hh (ae_restrict_of_forall_mem measurableSet_Ioi
    fun s hs => hb s (hz.trans (le_of_lt hs)))

end NavierStokes.Layers
