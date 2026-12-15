module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# A polynomial replacement for the square-root amplitudes

Use one wave for each ordered pair (k,l) in the frame, with direction u_l.
There are 9 planar or 81 spatial pairs, hence 18 or 162 real fields after
taking real and imaginary parts. Their extra quadratic term is isotropic
and contributes -κ ρ / 2 to the pressure, where ρ = χ² + ∑ (m_k/2)².
Here κ is 18 in 2D and 36 in 3D.

The condition χM=M holds because the cutoff is one on the support of M.
Each coordinate m_k is a fixed linear combination of entries of M and
therefore vanishes off that support. The polynomial amplitudes vanish off
the support of χ. No pointwise positive square root or uniform shift is
required in this part of the construction.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

variable {L I : Type*} [Fintype L] [DecidableEq L] [DecidableEq I]

def amplitude (m : L → ℝ) (χ : ℝ) (k l : L) : ℝ :=
  m k / 2 + if k = l then χ else 0

def shift (m : L → ℝ) (χ : ℝ) : ℝ :=
  χ ^ 2 + ∑ k, (m k / 2) ^ 2

omit [Fintype L] in
theorem amplitude_zero (m : L → ℝ) (hm : ∀ k, m k = 0) (k l : L) :
    amplitude m 0 k l = 0 := by
  simp [amplitude, hm]

theorem amplitude_sum (m : L → ℝ) (χ : ℝ) (l : L) :
    ∑ k, amplitude m χ k l ^ 2 = shift m χ + χ * m l := by
  have h (k : L) : amplitude m χ k l ^ 2 =
      (m k / 2) ^ 2 + if k = l then χ ^ 2 + χ * m k else 0 := by
    unfold amplitude
    split <;> ring1
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq', shift]
  ring1

/-- The frame identity takes `resolve_shift` from either Waves or Planar.
We isolate the isotropic term by evaluating that affine identity at 0 and 1. -/
theorem polynomial_squares
    (M : I → I → ℝ) (u : L → I → ℝ) (m : L → ℝ) (κ χ : ℝ)
    (resolve : ∀ C i j, ∑ l, (C + m l) * u l i * u l j =
      M i j + if i = j then κ * C else 0)
    (cutoff : ∀ i j, M i j ≠ 0 → χ = 1) (i j : I) :
    ∑ k, ∑ l, (amplitude m χ k l * u l i) * (amplitude m χ k l * u l j) =
      M i j + if i = j then κ * shift m χ else 0 := by
  have coordinates : (∑ l, m l * u l i * u l j) = M i j := by
    simpa using resolve 0 i j
  have tight : (∑ l, u l i * u l j) = if i = j then κ else 0 := by
    have h := resolve 1 i j
    simp only [add_mul, one_mul, Finset.sum_add_distrib, coordinates, mul_one] at h
    rw [add_comm (M i j)] at h
    exact add_right_cancel h
  have fixed : χ * M i j = M i j := by
    by_cases h : M i j = 0
    · rw [h, mul_zero]
    · rw [cutoff i j h, one_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (shift m χ * (u l i * u l j) + χ * (m l * u l i * u l j)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      calc
        _ = (∑ k, amplitude m χ k l ^ 2) * (u l i * u l j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring1
        _ = _ := by rw [amplitude_sum]; ring1
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tight, coordinates, fixed]
      split <;> ring1

end
end NavierStokes.Stress
