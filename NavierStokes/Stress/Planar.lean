module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar version of the compact stress frame

The horizontal component has only a mass obstruction. The symbol,
cutoff, phase cancellation and pressure balance are shared with the
three-dimensional argument, but the frame constant here is 18.
-/

@[expose] public section

namespace NavierStokes.Stress.Planar

noncomputable section

abbrev Pair := Fin 2 → ℝ
abbrev Tensor := Fin 2 → Pair

def symbol (ξ : Pair) : Pair := ![ξ 0 * ξ 1, -(ξ 0 ^ 2)]

def frequency : Fin 3 → Pair := ![![1,3], ![1,-3], ![2,0]]

def direction : Fin 3 → Pair := ![![3,-1], ![-3,-1], ![0,-4]]

theorem symbol_frequency (l : Fin 3) : symbol (frequency l) = direction l := by
  funext i
  fin_cases l <;> fin_cases i <;> norm_num [symbol, frequency, direction]

def coefficient (M : Tensor) : Fin 3 → ℝ :=
  ![M 0 0 / 18 - M 0 1 / 6, M 0 0 / 18 + M 0 1 / 6, (M 1 1 - M 0 0 / 9) / 16]

theorem resolve_shift (M : Tensor) (symm : ∀ i j, M i j = M j i) (C : ℝ) (i j : Fin 2) :
    ∑ l : Fin 3, (C + coefficient M l) * direction l i * direction l j =
    M i j + if i = j then 18 * C else 0 := by
  have h10 := symm 1 0
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, direction, coefficient, h10] <;> ring

/-- The cutoff does not change M wherever it is nonzero. -/
theorem resolve_squares (M : Tensor) (symm : ∀ i j, M i j = M j i) (C χ : ℝ)
    (cutoff : ∀ i j, M i j ≠ 0 → χ = 1)
    (α : Fin 3 → ℝ) (hsq : ∀ l, α l ^ 2 = χ ^ 2 * (C + coefficient M l)) (i j : Fin 2) :
    ∑ l : Fin 3, (α l * direction l i) * (α l * direction l j) =
    M i j + if i = j then 18 * C * χ ^ 2 else 0 := by
  calc
    _ = χ ^ 2 * ∑ l : Fin 3, (C + coefficient M l) * direction l i * direction l j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show χ ^ 2 * ((C + coefficient M l) * direction l i * direction l j) =
        χ ^ 2 * (C + coefficient M l) * direction l i * direction l j by ring, ← hsq]
      ring
    _ = _ := by
      rw [resolve_shift M symm]
      by_cases h : M i j = 0
      · split <;> rw [h] <;> ring
      · rw [cutoff i j h]
        split <;> ring

/-- A planar stress needs just one scalar primitive. The second row can be
chosen by reflection of the off-diagonal entry because its divergence is free. -/
theorem horizontal_stress {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (d : Fin 2 → V →+ V) (mass : V →+ W) (P T : Fin 2 → V → V)
    (fundamental : ∀ i x, d i (T i x) = x - P i x)
    (fubini : ∀ x, mass x = 0 → P 1 (P 0 x) = 0)
    (a : V) (ma : mass a = 0) :
    ∃ M : Fin 2 → Fin 2 → V, (∀ i j, M i j = M j i) ∧ (∑ j, d j (M 0 j)) = a := by
  refine ⟨![![T 0 a, T 1 (P 0 a)], ![T 1 (P 0 a), 0]], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [Fin.sum_univ_succ, fundamental, fubini a ma]

end
end NavierStokes.Stress.Planar
