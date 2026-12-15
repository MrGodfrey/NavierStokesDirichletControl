module

public import NavierStokes.Observability.HeatInterval
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing through the two singular time endpoints

The nonnegative target need only be locally integrable. Its full
integrability is deduced from the bounds on compact subintervals
before the corresponding real integral is used.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

theorem open_estimate {l C : ℝ} {F E : ℝ → ℝ} (hl : 0 < l)
    (h0 : Tendsto E (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto E (𝓝[<] l) (𝓝 0))
    (hn : ∀ t ∈ Ioo 0 l, 0 ≤ F t)
    (h : ∀ a b, a ≤ b → Icc a b ⊆ Ioo 0 l → IntegrableOn F (Ioc a b) ∧
      (∫ t in Ioc a b, F t) + (E b - E a) ≤ C) :
    IntegrableOn F (Ioc 0 l) ∧ (∫ t in Ioc 0 l, F t) ≤ C := by
  let a := fun t => if t ∈ Ioo 0 (l/2) then t else l/4
  let b := fun t => l - a t
  have ha (t) : a t ∈ Ioo 0 (l/2) := by
    unfold a
    split
    · assumption
    exact ⟨by linarith,by linarith⟩
  have h₁ : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) tendsto_id).congr'
    filter_upwards [Ioo_mem_nhdsGT (half_pos hl)] with t ht using (ite_eq_left ht).symm
  have h₂ : Tendsto b (𝓝[>] 0) (𝓝 l) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := l)).sub h₁
  have h₃ := h0.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₁,Eventually.of_forall fun t => (ha t).1⟩)
  have h₄ := h1.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₂,Eventually.of_forall fun t => sub_lt_self _ (ha t).1⟩)
  have h₅ : Tendsto (fun t => E (b t) - E (a t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero,Function.comp_apply] using h₄.sub h₃
  have hsub (t) : Icc (a t) (b t) ⊆ Ioo 0 l :=
    fun _ hx => ⟨(ha t).1.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ (ha t).1)⟩
  have hab (t) : a t ≤ b t := by unfold b; linarith [(ha t).2]
  have H (t) := h _ _ (hab t) (hsub t)
  have hi : IntegrableOn F (Ioc 0 l) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := C+1)
      (fun t => (H t).1) h₁ h₂ ?_
    filter_upwards [h₅.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with t ht
    have he : (∫ x in Ioc (a t) (b t), ‖F x‖) = ∫ x in Ioc (a t) (b t), F x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Real.norm_of_nonneg (hn x (hsub t (Ioc_subset_Icc_self hx)))
    rw [he]
    change -1 < E (b t) - E (a t) at ht
    linarith only [ht,(H t).2]
  have ht : Tendsto (fun t => ∫ x in Ioc (a t) (b t), F x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc 0 l, F x)) := by
    refine ((aecover_Ioc_of_Ioc h₁ h₂).integral_tendsto_of_countably_generated hi).congr ?_
    intro t
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr]
    exact fun _ hx => Ioo_subset_Ioc_self (hsub t (Ioc_subset_Icc_self hx))
  refine ⟨hi,?_⟩
  simpa only [add_zero] using le_of_tendsto (ht.add h₅)
    (Eventually.of_forall fun t => (H t).2)

end NavierStokes.Observability.Heat
