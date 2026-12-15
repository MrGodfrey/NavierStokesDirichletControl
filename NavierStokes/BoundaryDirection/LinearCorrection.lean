module

public import NavierStokes.BoundaryDirection.LinearEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong linear wall correction

The full field satisfies the homogeneous momentum equation, with size proportional to the second mixed derivatives of the wall extension.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable [NeZero d]

theorem linear_correction (D : Domain d) (B : Background d) (p q : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b R : ℝ} {A : Background d},
      p ≤ a → b ≤ q → a ≤ b → b-a ≤ 1 → 0 ≤ R →
      (∀ t ∈ Icc a b, ∀ x ∈ D.carrier, JetBound 2 A.field (t,x) R) →
      (∀ x, A.field (a,x) = 0) → (∀ t x, Piola.div (A.slice t) x = 0) →
      ∃ v e, WallEvolution D B A a b 0 v e (L*R) := by
  obtain ⟨M,hM,hB⟩ := forward_bound B D p q
  obtain ⟨C,hC,hf⟩ := counter_bound D B p q 0
  let K := ‖D.vectorSobolevEmbed 0‖ * (C * ‖D.scalarOne‖)
  have hK : 0 ≤ K := by unfold K; positivity
  have hm := zero_le_one.trans (strongCost_ge hM)
  have hn := bodyCost_nonneg D
  refine ⟨bodyCost D + (1+‖shiftedH2 D‖)*(strongCost M*K),by positivity,?_⟩
  intro a b R A hp hq hab hl hR h h₀ hd
  have hc := hB.restrict hp hq
  have hr := mul_nonneg hK hR
  have hg : TimeBound a b (counterLoad D B A) (K*R) := by
    refine TimeBound.of_continuous hab hl hr
      (bodySlice_continuous D (counter_smooth B A).continuous).continuousOn (fun t ht => ?_)
    have hs := Icc_subset_Icc hp hq ht
    exact (body_time_bound D (counter_smooth B A) (j:=0) (mul_nonneg hC hR)
      (fun x hx => hf hs hx (h t ht x hx))).base.trans (le_of_eq (by unfold K; ring))
  obtain ⟨hf',hL⟩ := hg
  obtain ⟨v,s,hv⟩ := Linear.solve D.massInclusion_compact D.massInclusion_injective
    hc.continuous hf' hab 0
  have hk := form_bounds hv D.massInclusion_compact D.massInclusion_injective hab hl hc
    (by rw [norm_zero]; exact hr) hf' hL
  have h₁ := body_state D A hab hl hR h
  have h₂ := StrongState.of_form hv hab hk
  obtain ⟨P,hP,hp'⟩ := momentum_of_solution hv hf'
  refine ⟨v,bodyRate D A + s,?_,(h₁.add h₂).mono (le_of_eq (by ring)),?_,P,hP,?_⟩
  · rw [total_off D v h₀,hv.strong.initial]
  · intro t
    exact Remainder.totalJet_divFree (G := A)
      (SmoothSolenoidal.of_piola (A.slice_smooth t).contDiffOn (fun x _ => hd t x)) v
  filter_upwards [hp'] with t ht
  have he := momentum_add (body_momentum D B A t) ht
  rw [neg_add_cancel,zero_add] at he
  exact he

end NavierStokes.BoundaryDirection
