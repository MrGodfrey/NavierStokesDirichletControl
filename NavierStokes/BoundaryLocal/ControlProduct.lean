module

public import NavierStokes.BoundaryLocal.ControlJet
public import NavierStokes.BoundaryLocal.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivative estimates for the cut-off solution on the expanded cylinder -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Pressure Boundary

variable {d : ℕ} [NeZero d] (D : Domain d) (G : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (l : ℕ)

namespace SmoothControl

include hd in
theorem field_all :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {K : Set (Point d)} {a h σ R : ℝ}
        {y : D.VGraph} {F : NavierStokes.Force d} {w : ℝ → D.VGraph} {e : D.Path},
      SmoothControl D G K a h y σ R F w e → p ≤ a → a+h ≤ q → 0 < σ → σ ≤ 1 →
      ∀ t ∈ Ioo a (a+h), a+σ ≤ t → ∀ x ∈ closure D.carrier, ∀ j ≤ l,
      ‖iteratedFDerivWithin ℝ j (field (D.massInclusion ∘ w))
        (Ioo a (a+h) ×ˢ closure D.carrier) (t,x)‖ ≤ C * σ⁻¹^N * R := by
  choose C hC N hn using field_estimate D G hd p q
  let s := Finset.range (l+1)
  have hc : ∀ j ∈ s, 0 ≤ C j := fun j _ => zero_le_one.trans (hC j)
  refine ⟨1+∑ j ∈ s, C j,le_add_of_nonneg_right (Finset.sum_nonneg hc),
    ∑ j ∈ s, N j,?_⟩
  intro K a h σ R y F w e H hp hq hσ hs t ht hgap x hx j hj
  have hm : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hr := (norm_nonneg _).trans (H.form t (Ioo_subset_Icc_self ht))
  refine (hn j H hp hq hσ hs t ht hgap x hx).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((Finset.single_le_sum hc hm).trans (le_add_of_nonneg_left zero_le_one))
    (pow_le_pow_right₀ ((one_le_inv₀ hσ).mpr hs)
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hm))
    (by positivity) (add_nonneg zero_le_one (Finset.sum_nonneg hc))) hr

include hd in
theorem product_estimate :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {K : Set (Point d)} {a h σ R : ℝ}
        {y : D.VGraph} {F : NavierStokes.Force d} {w : ℝ → D.VGraph} {e : D.Path},
      SmoothControl D G K a h y σ R F w e → p ≤ a → a+h ≤ q → 0 < σ → σ ≤ 1 → σ ≤ h/12 →
      ∀ t ∈ Ioo a (a+h), a+σ ≤ t → ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ l (fun z : SpaceTime d => cutoff a h σ z.1 •
          field (D.massInclusion ∘ w) z)
        (Ioo a (a+h) ×ˢ closure D.carrier) (t,x)‖ ≤ C * σ⁻¹^N * R := by
  obtain ⟨C,hC,N,hc⟩ := field_all D G hd p q l
  obtain ⟨A,hA,ha⟩ := cutoff_spacetime_bound d l
  refine ⟨2^l*A*C,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hC,l+N,?_⟩
  intro K a h σ R y F w e H hp hq hσ hs hh t ht hgap x hx
  have hd' := (isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ) (s := Ioo a (a+h))).prod D.uniqueDiffOn_closure
  have hz : (t,x) ∈ Ioo a (a+h) ×ˢ closure D.carrier := ⟨ht,hx⟩
  have hχ : ContDiff ℝ ∞ (cutoff a h σ ∘ Prod.fst : SpaceTime d → ℝ) :=
    (cutoff_smooth _ _ _).comp contDiff_fst
  have hb := hc H hp hq hσ hs t ht hgap x hx
  have hr := zero_le_one.trans hA
  refine (norm_iteratedFDerivWithin_smul_le hχ.contDiffOn
    (field_smooth isOpen_Ioo (H.orders hd)) hd' hz (by simp : (l : ℕ∞ω) ≤ ∞)).trans ?_
  refine (Finset.sum_le_sum (g := fun j => (l.choose j : ℝ) * (A * σ⁻¹^l) * (C * σ⁻¹^N * R))
    ?_).trans ?_
  · intro j hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hd' (hχ.contDiffAt.of_le (by simp)) hz]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (ha hσ hs hh a (t,x) j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity))
      (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
  rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,
    Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact le_of_eq (by ring)

end SmoothControl

end NavierStokes.Linear
