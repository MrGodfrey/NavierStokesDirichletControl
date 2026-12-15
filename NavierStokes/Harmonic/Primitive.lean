module

public import NavierStokes.Harmonic.Rate
public import NavierStokes.Remainder.Form
public import NavierStokes.Linear.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled primitives of oscillatory loads

The primitive need only be accurate in form dual norm. All three
smallness conditions are stable under finite superposition. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


variable {K L : ℝ} {p r : ℝ → H}

structure Primitive (i : V →L[ℝ] H) (δ K a b : ℝ) (f : ℝ → H) : Prop where
  continuous : ContinuousOn f (Icc a b)
  exists_budget : ∃ p : ℝ → H, ContDiff ℝ 1 p ∧
    ∀ t ∈ Icc a b, Budget i δ K (f t) (p t) (deriv p t)

namespace Primitive
omit [CompleteSpace V] [CompleteSpace H]

theorem mono (h : Primitive i δ K a b f) (hδ : 0 ≤ δ) (hK : K ≤ L) :
    Primitive i δ L a b f := by
  obtain ⟨p,hp,hb⟩ := h.exists_budget
  exact ⟨h.continuous,p,hp,fun t ht => (hb t ht).mono hδ hK⟩

theorem add (h : Primitive i δ K a b f) (k : Primitive i δ L a b g)
    (hδ : 0 ≤ δ) : Primitive i δ (K+L) a b (f+g) := by
  obtain ⟨p,hp,hb⟩ := h.exists_budget
  obtain ⟨q,hq,he⟩ := k.exists_budget
  refine ⟨h.continuous.add k.continuous,p+q,hp.add hq,fun t ht => ?_⟩
  rw [((hp.differentiable (by norm_num) t).hasDerivAt.add
    (hq.differentiable (by norm_num) t).hasDerivAt).deriv]
  exact (hb t ht).add (he t ht) hδ

theorem zero : Primitive i δ 0 a b 0 := by
  refine ⟨continuousOn_const,0,contDiff_const,fun t _ => ?_⟩
  simpa using (Budget.zero (i := i) (δ := δ))

theorem sum {ι : Type*} {F : ι → ℝ → H} (hδ : 0 ≤ δ)
    (h : ∀ j, Primitive i δ K a b (F j)) (U : Finset ι) :
    Primitive i δ (U.card * K) a b (∑ j ∈ U, F j) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (zero (i := i) (δ := δ) (a := a) (b := b))
  | @insert j U hj ih =>
    simp only [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert hj]
    rw [add_comm (U.card * K)]
    exact (h j).add ih hδ

theorem of_norm (hi : ∀ v, ‖i v‖ ≤ ‖v‖) (hd : δ ∈ Ioc 0 1)
    (hf : ContinuousOn f (Icc a b)) (hb : ∀ t ∈ Icc a b, ‖f t‖ ≤ K) :
    Primitive i δ K a b f := by
  refine ⟨hf,0,contDiff_const,fun t ht => ?_⟩
  simpa using Budget.of_norm hi hd (hb t ht)

theorem mem (h : Primitive i δ K a b f) : MemLp f 2 (timeMeasure a b) := by
  exact (Energy.Galerkin.continuous_memLp_two h.continuous).mono_measure
    (Measure.restrict_mono_set _ Ioo_subset_Icc_self)

theorem restrict (h : Primitive i δ K a b f) (ha : a ≤ s) (hb : t ≤ b) :
    Primitive i δ K s t f := by
  obtain ⟨p,hp,hb'⟩ := h.exists_budget
  exact ⟨h.continuous.mono (Icc_subset_Icc ha hb),p,hp,
    fun r hr => hb' r (Icc_subset_Icc ha hb hr)⟩

end Primitive

end NavierStokes.Harmonic
