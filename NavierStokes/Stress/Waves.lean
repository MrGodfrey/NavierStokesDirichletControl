module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integer wave vectors for Step 2 of `lem:compactstress`

The nine non-unit outputs of the symbol give a resolution of 36 Id.
This replaces choosing a generic rotation. The pressure contribution of the
constant shift is therefore -18 C χ² instead of -3 C χ² / 2.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

abbrev Triple := Fin 3 → ℝ
abbrev Tensor := Fin 3 → Triple

/-- Symbol of (-∂₁∂₃, -∂₂∂₃, ∂₁² + ∂₂²). -/
def symbol (ξ : Triple) : Triple :=
  ![ξ 0 * ξ 2, ξ 1 * ξ 2, -(ξ 0 ^ 2 + ξ 1 ^ 2)]

def frequency : Fin 9 → Triple :=
  ![![1,0,4], ![-1,0,4], ![0,1,4], ![0,-1,4],
    ![1,1,1], ![1,-1,1], ![-1,1,1], ![-1,-1,1], ![2,0,0]]

def direction : Fin 9 → Triple :=
  ![![4,0,-1], ![-4,0,-1], ![0,4,-1], ![0,-4,-1],
    ![1,1,-2], ![1,-1,-2], ![-1,1,-2], ![-1,-1,-2], ![0,0,-4]]

theorem symbol_frequency (l : Fin 9) : symbol (frequency l) = direction l := by
  funext i
  fin_cases l <;> fin_cases i <;> norm_num [symbol, frequency, direction]

/-- A fixed linear choice of coordinates in the nine tensor squares. -/
def coefficient (M : Tensor) : Fin 9 → ℝ :=
  ![M 0 0 / 32 - M 0 2 / 8, M 0 0 / 32 + M 0 2 / 8,
    M 1 1 / 32 - M 1 2 / 8, M 1 1 / 32 + M 1 2 / 8,
    M 0 1 / 4, -M 0 1 / 4, -M 0 1 / 4, M 0 1 / 4,
    M 2 2 / 16 - (M 0 0 + M 1 1) / 256]

set_option maxHeartbeats 800000 in
theorem resolve_shift (M : Tensor) (symm : ∀ i j, M i j = M j i) (C : ℝ) (i j : Fin 3) :
    ∑ l : Fin 9, (C + coefficient M l) * direction l i * direction l j =
    M i j + if i = j then 36 * C else 0 := by
  have h10 := symm 1 0
  have h20 := symm 2 0
  have h21 := symm 2 1
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, direction, coefficient, h10, h20, h21] <;> ring

/-- The cutoff does not change M wherever it is nonzero. -/
theorem resolve_squares (M : Tensor) (symm : ∀ i j, M i j = M j i) (C χ : ℝ)
    (cutoff : ∀ i j, M i j ≠ 0 → χ = 1)
    (α : Fin 9 → ℝ) (hsq : ∀ l, α l ^ 2 = χ ^ 2 * (C + coefficient M l)) (i j : Fin 3) :
    ∑ l : Fin 9, (α l * direction l i) * (α l * direction l j) =
    M i j + if i = j then 36 * C * χ ^ 2 else 0 := by
  calc
    _ = χ ^ 2 * ∑ l : Fin 9, (C + coefficient M l) * direction l i * direction l j := by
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

end
end NavierStokes.Stress
