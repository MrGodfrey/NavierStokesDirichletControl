module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Algebraic part of the compact symmetric stress construction

In Step 1 of `lem:compactstress`, V is to be instantiated with a space of
compactly supported smooth fields, W with the corresponding time functions.
This file separates the scalar divergence problem and integration by parts
from the tensor calculation. Indices start at zero.
-/

@[expose] public section

namespace NavierStokes.Stress

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Convert antisymmetry in the first two slots into antisymmetry in the last two. -/
noncomputable def correction (H : ι → ι → ι → V) (i j k : ι) : V :=
  (1 / 2 : ℝ) • (H i j k + H k i j - H j k i)

theorem correction_skew {H : ι → ι → ι → V}
    (h : ∀ i j k, H i j k = -H j i k) (i j k : ι) :
    correction H i j k = -correction H i k j := by
  unfold correction
  rw [h i k j, h j i k, h k j i]
  module

theorem correction_sub {H : ι → ι → ι → V}
    (h : ∀ i j k, H i j k = -H j i k) (i j k : ι) :
    correction H i j k - correction H j i k = H i j k := by
  unfold correction
  rw [h j i k, h k j i, h i k j]
  module

variable [Fintype ι] (D : ι → V →ₗ[ℝ] V)

/-- Contract a vector field against the differentiations D. -/
def div (v : ι → V) : V := ∑ j, D j (v j)

theorem div_sub (u v : ι → V) :
    div D (fun j => u j - v j) = div D u - div D v := by
  simp only [div, map_sub, Finset.sum_sub_distrib]

theorem div_div_skew (hD : ∀ j k x, D j (D k x) = D k (D j x))
    (T : ι → ι → V) (h : ∀ j k, T j k = -T k j) :
    div D (fun j => div D (T j)) = 0 := by
  have hneg : div D (fun j => div D (T j)) = -div D (fun j => div D (T j)) := by
    simp only [div, map_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h j k, map_neg, map_neg, hD]
  have half (x : V) : x = (1 / 2 : ℝ) • (x + x) := by module
  rw [half (div D _), neg_eq_iff_add_eq_zero.mp hneg.symm, smul_zero]

/-- The corrected row primitive M. -/
noncomputable def symmetrize (R : ι → ι → V) (H : ι → ι → ι → V) (i j : ι) : V :=
  R i j + div D (correction H i j)

theorem symmetrize_div (hD : ∀ j k x, D j (D k x) = D k (D j x))
    (R : ι → ι → V) {H : ι → ι → ι → V}
    (h : ∀ i j k, H i j k = -H j i k) (i : ι) :
    div D (symmetrize D R H i) = div D (R i) := by
  have hz := div_div_skew D hD (correction H i) (correction_skew h i)
  unfold div at hz ⊢
  simp only [symmetrize, div, map_add, Finset.sum_add_distrib, hz, add_zero]

theorem symmetrize_symm (R : ι → ι → V) {H : ι → ι → ι → V}
    (h : ∀ i j k, H i j k = -H j i k)
    (hR : ∀ i j, div D (H i j) = R j i - R i j) (i j : ι) :
    symmetrize D R H i j = symmetrize D R H j i := by
  have he := div_sub D (correction H i j) (correction H j i)
  simp only [correction_sub h, hR] at he
  unfold symmetrize
  rw [sub_eq_iff_eq_add.mp he]
  module

/-- A fixed linear scalar primitive B on arbitrary inputs need only invert
divergence on the kernel of the spatial integral. -/
theorem exists_symmetric_div [DecidableEq ι]
    (hD : ∀ j k x, D j (D k x) = D k (D j x))
    (mass : V →ₗ[ℝ] W) (moment : ι → V →ₗ[ℝ] W)
    (parts : ∀ i j v, moment i (D j v) = if i = j then -mass v else 0)
    (B : ι → V →ₗ[ℝ] V) (rightInv : ∀ v, mass v = 0 → div D (fun k => B k v) = v)
    (f : ι → V) (hf : ∀ i, mass (f i) = 0)
    (rot : ∀ i j, moment i (f j) = moment j (f i)) :
    ∃ M : ι → ι → V, (∀ i j, M i j = M j i) ∧ ∀ i, div D (M i) = f i := by
  let R := fun i k => B k (f i)
  have hr (i) : div D (R i) = f i := rightInv _ (hf i)
  have first (i j) : moment i (f j) = -mass (R j i) := by
    rw [← hr j]
    simp [div, map_sum, parts]
  let H := fun i j k => B k (R j i - R i j)
  have hs (i j k) : H i j k = -H j i k := by
    simp only [H, map_sub, neg_sub]
  have ht (i j) : div D (H i j) = R j i - R i j := by
    apply rightInv
    rw [map_sub, sub_eq_zero]
    exact neg_injective ((first i j).symm.trans ((rot i j).trans (first j i)))
  exact ⟨symmetrize D R H, symmetrize_symm D R hs ht,
    fun i => (symmetrize_div D hD R hs i).trans (hr i)⟩

/-- Complete the horizontal components with a pair of bump derivatives, then
solve the symmetric divergence problem. The lift `bump` multiplies a time
function by the fixed spatial test of integral one. -/
theorem horizontal_stress
    (d : Fin 3 → V →ₗ[ℝ] V) (hd : ∀ j k x, d j (d k x) = d k (d j x))
    (mass : V →ₗ[ℝ] W) (moment : Fin 3 → V →ₗ[ℝ] W)
    (zero : ∀ j v, mass (d j v) = 0)
    (parts : ∀ i j v, moment i (d j v) = if i = j then -mass v else 0)
    (bump : W → V) (unit : ∀ x, mass (bump x) = x)
    (B : Fin 3 → V →ₗ[ℝ] V) (rightInv : ∀ v, mass v = 0 → div d (fun k => B k v) = v)
    (a b : V) (ma : mass a = 0) (mb : mass b = 0) (rot : moment 0 b = moment 1 a) :
    ∃ M : Fin 3 → Fin 3 → V, (∀ i j, M i j = M j i) ∧
      div d (M 0) = a ∧ div d (M 1) = b := by
  let c := -d 0 (bump (moment 2 a)) - d 1 (bump (moment 2 b))
  let f : Fin 3 → V := ![a, b, c]
  have hm (i) : mass (f i) = 0 := by
    fin_cases i <;> simp [f, c, ma, mb, zero]
  have hr (i j) : moment i (f j) = moment j (f i) := by
    fin_cases i <;> fin_cases j <;> simp [f, c, parts, unit, rot]
  obtain ⟨M, hM, hdiv⟩ := exists_symmetric_div d hd mass moment parts B rightInv f hm hr
  exact ⟨M, hM, hdiv 0, hdiv 1⟩

/-- Fixed linear box primitive in three dimensions. P projects one coordinate
onto a unit bump times the partial integral. T is the primitive of Id - P
in that coordinate. They need no commutation hypotheses. -/
def boxPrimitive (P T : Fin 3 → V →ₗ[ℝ] V) : Fin 3 → V →ₗ[ℝ] V :=
  ![T 0, (T 1).comp (P 0), (T 2).comp ((P 1).comp (P 0))]

theorem boxPrimitive_div (d P T : Fin 3 → V →ₗ[ℝ] V)
    (fundamental : ∀ i v, d i (T i v) = v - P i v) (v : V) :
    div d (fun k => boxPrimitive P T k v) = v - P 2 (P 1 (P 0 v)) := by
  simp [div, boxPrimitive, Fin.sum_univ_succ, fundamental]

/-- Reduction of Step 1 to coordinate primitives, Fubini and integration by
parts. All operators act on the same space, so the construction can retain
a prescribed common support box. -/
theorem horizontal_stress_of_box
    (d : Fin 3 → V →ₗ[ℝ] V) (hd : ∀ j k x, d j (d k x) = d k (d j x))
    (mass : V →ₗ[ℝ] W) (moment : Fin 3 → V →ₗ[ℝ] W)
    (zero : ∀ j v, mass (d j v) = 0)
    (parts : ∀ i j v, moment i (d j v) = if i = j then -mass v else 0)
    (bump : W →ₗ[ℝ] V) (unit : ∀ x, mass (bump x) = x)
    (P T : Fin 3 → V →ₗ[ℝ] V)
    (fundamental : ∀ i v, d i (T i v) = v - P i v)
    (fubini : ∀ v, P 2 (P 1 (P 0 v)) = bump (mass v))
    (a b : V) (ma : mass a = 0) (mb : mass b = 0) (rot : moment 0 b = moment 1 a) :
    ∃ M : Fin 3 → Fin 3 → V, (∀ i j, M i j = M j i) ∧
      div d (M 0) = a ∧ div d (M 1) = b := by
  refine horizontal_stress d hd mass moment zero parts bump unit
    (boxPrimitive P T) ?_ a b ma mb rot
  intro v hv
  rw [boxPrimitive_div d P T fundamental v, fubini, hv, map_zero, sub_zero]

end NavierStokes.Stress
