module

public import NavierStokes.Stress.Frame
public import NavierStokes.Stress.Planar
public import NavierStokes.Stress.Potential
public import NavierStokes.Stress.Waves
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit pointwise leading identities in the two dimensions

The two results have the shape of the `leading` premise in `wave_balance`
after point evaluation, with real multiplication written for scalar action.
For an ordered pair p, the frequency uses only p.2.
-/

@[expose] public section

namespace NavierStokes.Stress

theorem principal_symbol (ξ : Triple) : principal 2 ξ = symbol ξ := by
  funext i
  fin_cases i <;> simp [principal, Fin.sum_univ_succ, symbol]
  ring

theorem spatial_leading (M : Tensor) (symm : ∀ i j, M i j = M j i) (χ : ℝ)
    (cutoff : ∀ i j, M i j ≠ 0 → χ = 1) (i j : Fin 3) :
    ∑ p : Fin 9 × Fin 9,
      (amplitude (coefficient M) χ p.1 p.2 * principal 2 (frequency p.2) i) *
      (amplitude (coefficient M) χ p.1 p.2 * principal 2 (frequency p.2) j) =
    M i j + if i = j then 36 * shift (coefficient M) χ else 0 := by
  simp only [Fintype.sum_prod_type, principal_symbol, symbol_frequency]
  exact polynomial_squares M direction (coefficient M) 36 χ (resolve_shift M symm) cutoff i j

namespace Planar

theorem principal_symbol (ξ : Pair) : principal 1 ξ = symbol ξ := by
  funext i
  fin_cases i <;> simp [principal, Fin.sum_univ_succ, symbol]
  ring

theorem planar_leading (M : Tensor) (symm : ∀ i j, M i j = M j i) (χ : ℝ)
    (cutoff : ∀ i j, M i j ≠ 0 → χ = 1) (i j : Fin 2) :
    ∑ p : Fin 3 × Fin 3,
      (amplitude (coefficient M) χ p.1 p.2 * principal 1 (frequency p.2) i) *
      (amplitude (coefficient M) χ p.1 p.2 * principal 1 (frequency p.2) j) =
    M i j + if i = j then 18 * shift (coefficient M) χ else 0 := by
  simp only [Fintype.sum_prod_type, principal_symbol, symbol_frequency]
  exact polynomial_squares M direction (coefficient M) 18 χ (resolve_shift M symm) cutoff i j

end Planar
end NavierStokes.Stress
