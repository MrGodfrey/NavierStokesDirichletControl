module

public import NavierStokes.BoundaryLocal.DriftLift
public import NavierStokes.BoundaryLocal.Jet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform coefficient bounds at all orders, stable under time reversal -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

noncomputable section

namespace NavierStokes.Linear

open Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {g : ℝ → E} {j : ℕ} {t a b R : ℝ}

theorem JetBound.compact (h : ContDiff ℝ ∞ g) (hI : IsCompact I) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, JetBound k g t C := by
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := hI.exists_bound_of_continuousOn h.continuous.continuousOn
    exact ⟨max C 0,le_max_right _ _,fun t ht => zero ((hC t ht).trans (le_max_left _ _))⟩
  | succ k ih =>
    obtain ⟨C,hC,hg⟩ := ih
    obtain ⟨A,hA⟩ := hI.exists_bound_of_continuousOn
      (h.continuous_iteratedFDeriv (by simp : ((k+1 : ℕ) : ℕ∞ω) ≤ ∞)).continuousOn
    refine ⟨max C A,hC.trans (le_max_left _ _),fun t ht n hn => ?_⟩
    rcases hn.eq_or_lt with rfl|he
    · exact (hA t ht).trans (le_max_right _ _)
    exact (hg t ht n (Nat.le_of_lt_succ he)).trans (le_max_left _ _)

theorem JetBound.reflect (h : JetBound j g (Linear.reflect a b t) R) :
    JetBound j (g ∘ Linear.reflect a b) t R := by
  intro n hn
  have he := h n hn
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Linear.reflect,Function.comp_def,
    iteratedDeriv_comp_const_sub,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at he ⊢
  exact he

variable {d : ℕ} {D : Domain d} {B : ℝ → HilbertMap D.VGraph D.Velocity}
    {M : ℕ → ℕ → ℝ}

structure DriftJet (D : Domain d) (B : ℝ → HilbertMap D.VGraph D.Velocity)
    (I : Set ℝ) (M : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ k j, 0 ≤ M k j
  smooth : ContDiff ℝ ∞ B
  base : ∀ j t, t ∈ I → JetBound j B t (M 0 j)
  lift : ∀ k, ∃ A : ℝ → D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1),
    ContDiff ℝ ∞ A ∧ (∀ j t, t ∈ I → JetBound j A t (M (k+1) j)) ∧
    ∀ t u v, D.vectorSobolevEmbed (k+2) u = D.massInclusion v →
      D.vectorSobolevEmbed (k+1) (A t u) = B t v - D.massInclusion v

namespace DriftJet

theorem of_lift (hB : ContDiff ℝ ∞ B) (hb : ∀ k, DriftLift D k B) (hi : IsCompact I) :
    ∃ M, DriftJet D B I M := by
  choose A ha he using hb
  choose C hC hg using JetBound.compact hB hi
  choose R hR hr using fun k => JetBound.compact (ha k) hi
  refine ⟨(fun k => Nat.casesOn k C R),?_,hB,hg,fun k => ⟨A k,ha k,hr k,he k⟩⟩
  rintro (_|k)
  · exact hC
  exact hR k

theorem mono {J : Set ℝ} (h : DriftJet D B I M) (hj : J ⊆ I) :
    DriftJet D B J M := by
  refine ⟨h.nonneg,h.smooth,fun j t ht => h.base j t (hj ht),fun k => ?_⟩
  obtain ⟨A,ha,hb,he⟩ := h.lift k
  exact ⟨A,ha,fun j t ht => hb j t (hj ht),he⟩

theorem reverse (h : DriftJet D B (Icc a b) M) :
    DriftJet D (B ∘ reflect a b) (Icc a b) M := by
  have hs : ContDiff ℝ ∞ (reflect a b) := contDiff_const.sub contDiff_id
  refine ⟨h.nonneg,h.smooth.comp hs,fun j t ht => (h.base j _ (reflect_mem ht)).reflect,fun k => ?_⟩
  obtain ⟨A,ha,hb,he⟩ := h.lift k
  exact ⟨A ∘ reflect a b,ha.comp hs,fun j t ht => (hb j _ (reflect_mem ht)).reflect,
    fun t => he (reflect a b t)⟩

end DriftJet

end NavierStokes.Linear
