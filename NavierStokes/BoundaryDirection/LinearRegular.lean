module

public import NavierStokes.BoundaryDirection.LinearSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth representatives of the complete linear solution

Uniform interior estimates are converted to derivatives of an ambient extension on a closed subinterval. The time gap may shrink.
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

namespace WallEvolution

theorem field_all (D : Domain d) (B : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a b R δ : ℝ} {A : Background d} {x : D.VGraph}
      {v : ℝ → D.VGraph} {e : D.Path}, WallEvolution D B A a b x v e R →
      p ≤ a → b ≤ q → b-a ≤ 1 →
      (∀ t ∈ Icc a b, ∀ y ∈ closure D.carrier, JetBound (3*l+2*d+3) A.field (t,y) R) →
      0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a+δ ≤ t → ∀ y ∈ closure D.carrier, ∀ j ≤ l,
      ‖iteratedFDerivWithin ℝ j (field (D.massInclusion ∘ v))
        (Ioo a b ×ˢ closure D.carrier) (t,y)‖ ≤ C * δ⁻¹^N * R := by
  choose C hC N hn using field_estimate D B hd p q
  let s := Finset.range (l+1)
  have hc : ∀ j ∈ s, 0 ≤ C j := fun j _ => zero_le_one.trans (hC j)
  refine ⟨1+∑ j ∈ s, C j,le_add_of_nonneg_right (Finset.sum_nonneg hc),
    ∑ j ∈ s, N j,?_⟩
  intro a b R δ A x v e H hp hq hl hA hδ hs t ht hgap y hy j hj
  have hm : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hr := (norm_nonneg _).trans (H.state.h1 t (Ioo_subset_Icc_self ht))
  refine (hn j H hp hq hl (fun z hz x hx => (hA z hz x hx).lower (by omega))
    hδ hs t ht hgap y hy).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((Finset.single_le_sum hc hm).trans (le_add_of_nonneg_left zero_le_one))
    (pow_le_pow_right₀ ((one_le_inv₀ hδ).mpr hs)
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hm))
    (by positivity) (add_nonneg zero_le_one (Finset.sum_nonneg hc))) hr

theorem regular (D : Domain d) (B : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a b R δ s : ℝ} {A : Background d} {x : D.VGraph}
      {v : ℝ → D.VGraph} {e : D.Path}, WallEvolution D B A a b x v e R →
      p ≤ a → b ≤ q → b-a ≤ 1 →
      (∀ t ∈ Icc a b, ∀ y ∈ closure D.carrier, JetBound (3*k+2*d+3) A.field (t,y) R) →
      0 < δ → δ ≤ 1 → a+δ < s → s < b →
      ∃ U : SpaceTime d → Point d, ContDiff ℝ ∞ U ∧
        (∀ t ∈ Icc (a+δ) s, ⇑(D.H1Embed (totalJet D A v t)) =ᵐ[D.bulk] sectionAt U t) ∧
        ∀ t ∈ Icc (a+δ) s, ∀ y ∈ closure D.carrier, JetBound k U (t,y) (C*δ⁻¹^N*R) := by
  obtain ⟨C,hC,N,hc⟩ := field_all D B hd p q k
  refine ⟨C+1,by linarith,N,?_⟩
  intro a b R δ s A x v e H hp hq hl hA hδ hs ha hb
  have ht : Icc (a+δ) s ⊆ Ioo a b := Icc_subset_Ioo (by linarith) hb
  have hm := prod_mono ht (Subset.rfl : closure D.carrier ⊆ closure D.carrier)
  have hf := field_smooth isOpen_Ioo (H.orders hd)
  obtain ⟨V,hV,_,he⟩ := D.extend_cylinder (hf.mono hm)
  refine ⟨A.field+V,A.smooth.add hV,?_,?_⟩
  · intro t h
    change ⇑(totalJet D A v t).val.fst =ᵐ[D.bulk] _
    rw [totalJet_fst]
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
      Lp.coeFn_add (bodySlice D A.smooth.continuous t) (D.VEmbed (v t)),
      bodySlice_ae D A.smooth.continuous t,field_ae (H.orders hd) (ht h)] with y hy hm' h₁ h₂
    exact hm'.trans (congrArg₂ (· + ·) h₁ (h₂.symm.trans (he ⟨h,subset_closure hy⟩)))
  intro t h y hy
  have hJ : JetBound k A.field (t,y) R :=
    (hA t (Ioo_subset_Icc_self (ht h)) y hy).lower (by omega)
  have hK : JetBound k V (t,y) (C*δ⁻¹^N*R) := by
    intro j hj
    have hd₁ := (uniqueDiffOn_Icc ha).prod D.uniqueDiffOn_closure
    have hd₂ := (isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ) (s := Ioo a b)).prod D.uniqueDiffOn_closure
    have hu : (t,y) ∈ Icc (a+δ) s ×ˢ closure D.carrier := ⟨h,hy⟩
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd₁ (hV.contDiffAt.of_le (by simp)) hu,
      iteratedFDerivWithin_congr he.symm hu,
      iteratedFDerivWithin_subset hm hd₁ hd₂ (hf.of_le (by simp)) hu]
    exact hc H hp hq hl hA hδ hs t (ht h) h.1 y hy j hj
  refine (hJ.add hK A.smooth.contDiffAt hV.contDiffAt).mono ?_
  have hle := le_mul_of_one_le_left hJ.nonneg (one_le_pow₀ (n:=N) ((one_le_inv₀ hδ).mpr hs))
  linarith only [hle]

end WallEvolution

end NavierStokes.BoundaryDirection
