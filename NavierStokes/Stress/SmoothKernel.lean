module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# A smooth local relation among more rows than columns

Step 2 of lem:scalarcone, lines 3101–3117. Each pivot removes one row and
one column. The reduced matrix uses cross multiplication, so nowhere in
the construction does a row have to be divided by a function. A fixed
component of the relation is nonzero throughout the final open patch.
-/

@[expose] public section

namespace NavierStokes.Stress.SmoothKernel

open Set Topology
open scoped ContDiff

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [Fintype J]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] in
/-- Expansion of a relation after restoring the eliminated pivot row. -/
private theorem restore [DecidableEq I] (A : I → J → E → ℝ)
    (p : I) (q : J) (b : {i : I // i ≠ p} → E → ℝ) (x : E) (j : J) :
    ∑ i, (if h : i = p then -(∑ r, b r x * A r.val q x)
      else A p q x * b ⟨i, h⟩ x) * A i j x =
    ∑ r, b r x * (A p q x * A r.val j x - A r.val q x * A p j x) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p, dite_eq_left rfl, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_right i.property]
  ring

/-- Local nonvanishing left kernel on a smaller nonempty open set.
The ambient space need not be finite dimensional for this step. -/
theorem local_relation {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → E → ℝ) (dim : Fintype.card J < Fintype.card I)
    (U : Set E) (ho : IsOpen U) (hne : U.Nonempty)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (A i j) U) :
    ∃ (W : Set E) (u : I → E → ℝ), W ⊆ U ∧ IsOpen W ∧ W.Nonempty ∧
      (∀ i, ContDiffOn ℝ ∞ (u i) W) ∧ (∃ i, ∀ x ∈ W, u i x ≠ 0) ∧
      ∀ x ∈ W, ∀ j, ∑ i, u i x * A i j x = 0 := by
  classical
  by_cases zero : ∀ i j, ∀ x ∈ U, A i j x = 0
  · obtain ⟨p⟩ := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt dim)
    refine ⟨U, fun _ _ => 1, Subset.rfl, ho, hne, fun _ => contDiffOn_const,
      ⟨p, fun _ _ => one_ne_zero⟩, ?_⟩
    intro x hx j
    simp [fun i => zero i j x hx]
  push Not at zero
  obtain ⟨p, q, x₀, hx₀, hpq⟩ := zero
  let V := U ∩ (A p q) ⁻¹' ({0} : Set ℝ)ᶜ
  have hv : IsOpen V :=
    (smooth p q).continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  have hn : V.Nonempty := ⟨x₀, hx₀, hpq⟩
  have hsub : V ⊆ U := inter_subset_left
  let B := fun (i : {i : I // i ≠ p}) (j : {j : J // j ≠ q}) (x : E) =>
    A p q x * A i.val j.val x - A i.val q x * A p j.val x
  have hs (i j) : ContDiffOn ℝ ∞ (B i j) V :=
    (((smooth p q).mul (smooth i.val j.val)).sub
      ((smooth i.val q).mul (smooth p j.val))).mono hsub
  have cp := Fintype.card_congr (Equiv.optionSubtypeNe p)
  have cq := Fintype.card_congr (Equiv.optionSubtypeNe q)
  rw [Fintype.card_option] at cp cq
  obtain ⟨W, b, hw, hwo, hwn, hb, ⟨r, hr⟩, he⟩ :=
    local_relation B (by omega) V hv hn hs
  let u (i : I) (x : E) := if h : i = p then -(∑ k, b k x * A k.val q x)
    else A p q x * b ⟨i, h⟩ x
  have hwu := hw.trans hsub
  refine ⟨W, u, hwu, hwo, hwn, ?_, ⟨r.val, ?_⟩, ?_⟩
  · intro i
    by_cases h : i = p
    · simp only [u, dite_eq_left h]
      exact (ContDiffOn.sum fun k _ => (hb k).mul ((smooth k.val q).mono hwu)).neg
    · simp only [u, dite_eq_right h]
      exact ((smooth p q).mono hwu).mul (hb ⟨i, h⟩)
  · intro x hx
    simp only [u, dite_eq_right r.property]
    exact mul_ne_zero (show A p q x ≠ 0 from (hw hx).2) (hr x hx)
  · intro x hx j
    unfold u
    rw [restore]
    by_cases h : j = q
    · subst j
      exact Finset.sum_eq_zero fun i _ => by ring
    · exact he x hx ⟨j, h⟩
termination_by Fintype.card J
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := q) (by simp)

/-- Multiply a locally smooth scalar by a smooth bump. The coefficient may
be arbitrary outside W, since the product is locally zero there. -/
theorem smooth_cutoff {W : Set E} (ho : IsOpen W) (f g : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ W)
    (hg : ContDiffOn ℝ ∞ g W) : ContDiff ℝ ∞ fun x => f x * g x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hf.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds hx))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (ht h))] with y hy
    change f y = 0 at hy
    exact (congrArg (· * g y) hy).trans (zero_mul _)

/-- A nonzero global smooth left kernel vector with a common compact
support in U. The annihilation identity even holds outside U for arbitrary
values of the matrix there. -/
theorem compact_relation [FiniteDimensional ℝ E]
    (A : I → J → E → ℝ) (dim : Fintype.card J < Fintype.card I)
    (U : Set E) (ho : IsOpen U) (hne : U.Nonempty)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (A i j) U) :
    ∃ (K : Set E) (u : I → E → ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ K) ∧
      (∃ i, ∃ x ∈ U, u i x ≠ 0) ∧ ∀ x j, ∑ i, u i x * A i j x = 0 := by
  obtain ⟨W, b, hW, hw, ⟨x, hx⟩, hb, ⟨r, hr⟩, he⟩ :=
    local_relation A dim U ho hne smooth
  obtain ⟨f, ht, hc, hf, _, hfx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hw.mem_nhds hx)
  refine ⟨tsupport f, fun i y => f y * b i y, hc, ht.trans hW,
    fun i => ⟨smooth_cutoff hw f (b i) hf ht (hb i), tsupport_mul_subset_left⟩,
    ⟨r, x, hW hx, ?_⟩, ?_⟩
  · change f x * b r x ≠ 0
    rw [hfx, one_mul]
    exact hr x hx
  · intro y j
    simp only [mul_assoc, ← Finset.mul_sum]
    by_cases hy : y ∈ W
    · rw [he y hy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (f := f) (x := y) (fun h => hy (ht h)), zero_mul]

/-- A single compactly supported relation works simultaneously for every
parameter d, provided the rows have the same smooth coefficient matrix.
The reduced data may be chosen independently at each point. -/
theorem compact_annihilator [FiniteDimensional ℝ E] {D : Type*}
    (A : I → J → E → ℝ) (dim : Fintype.card J < Fintype.card I)
    (U : Set E) (ho : IsOpen U) (hne : U.Nonempty)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (rows : D → I → E → ℝ)
    (factor : ∀ d, ∀ x ∈ U, ∃ z : J → ℝ, ∀ i, rows d i x = ∑ j, A i j x * z j) :
    ∃ (K : Set E) (u : I → E → ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ K) ∧
      (∃ i, ∃ x ∈ U, u i x ≠ 0) ∧ ∀ d x, ∑ i, u i x * rows d i x = 0 := by
  obtain ⟨K, u, hc, hK, hu, hn, he⟩ := compact_relation A dim U ho hne smooth
  refine ⟨K, u, hc, hK, hu, hn, ?_⟩
  intro d x
  by_cases hx : x ∈ U
  · obtain ⟨z, hz⟩ := factor d x hx
    simp only [hz, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, he, zero_mul, Finset.sum_const_zero]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hz : u i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hK ((hu i).2 h)))
    rw [hz, zero_mul]

/-- The dimensions used for derivatives of order ≤4 in the plane and
the harmonic jet through order 5 in Step 2. -/
theorem fifteen_by_eleven [FiniteDimensional ℝ E]
    (A : Fin 15 → Fin 11 → E → ℝ) (U : Set E) (ho : IsOpen U) (hne : U.Nonempty)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (A i j) U) :
    ∃ (K : Set E) (u : Fin 15 → E → ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ K) ∧
      (∃ i, ∃ x ∈ U, u i x ≠ 0) ∧ ∀ x j, ∑ i, u i x * A i j x = 0 :=
  compact_relation A (by simp) U ho hne smooth

end NavierStokes.Stress.SmoothKernel
