module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

/-!
# Uniform remainder bound in any real seminorm

Use a seminorm of the full spatial vector field for each k, e.g. the
maximum of the uniform norms of the derivatives through order k. The two
coefficient tensors in `wave_balance` are independent of N. Once they are
known to belong to the smooth compactly supported function space, the
constant on the right depends only on those coefficients and the seminorm.
-/

@[expose] public section

namespace NavierStokes.Stress

variable {A : Type*} [CommRing A] [Module ℝ A] {I : Type*} [Fintype I]

/-- Multiplication by a constant field agrees with the real scalar action. -/
theorem constant_pow (t : A) (r : ℝ) (ht : ∀ a, t * a = r • a) (n : ℕ) (a : A) :
    t ^ n * a = r ^ n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ht, ih, ← mul_smul, pow_succ']

noncomputable def halfDiv (d : I → A →ₗ[ℝ] A) (B : I → I → A) (i : I) : A :=
  (1 / 2 : ℝ) • (∑ j, d j (B i j))

theorem halfDiv_remainder
    (d : I → A →ₗ[ℝ] A) (B C : I → I → A)
    (t : A) (r : ℝ) (ht : ∀ a, t * a = r • a) :
    halfDiv d (fun i j => t ^ 2 * B i j + t ^ 4 * C i j) =
      r ^ 2 • halfDiv d B + r ^ 4 • halfDiv d C := by
  have times (s : ℝ) (v : I → A) : (∑ j, s • v j) = s • ∑ j, v j := by
    let f : A →+ A := ⟨⟨fun x => s • x, smul_zero _⟩, smul_add s⟩
    exact (map_sum f v Finset.univ).symm
  funext i
  simp only [halfDiv, Pi.add_apply, Pi.smul_apply, constant_pow t r ht,
    map_add, map_smul, Finset.sum_add_distrib, times]
  module

/-- Triangle inequality and nonnegative homogeneity suffice. -/
theorem remainder_bound
    (d : I → A →ₗ[ℝ] A) (B C : I → I → A)
    (p : (I → A) → ℝ) (nonneg : ∀ f, 0 ≤ p f)
    (triangle : ∀ f g, p (f + g) ≤ p f + p g)
    (hom : ∀ r : ℝ, 0 ≤ r → ∀ f, p (r • f) = r * p f)
    (N : ℝ) (hN : 1 ≤ N) (t : A) (ht : ∀ a, t * a = N⁻¹ • a) :
    p (halfDiv d (fun i j => t ^ 2 * B i j + t ^ 4 * C i j)) ≤
      (N⁻¹) ^ 2 * (p (halfDiv d B) + p (halfDiv d C)) := by
  rw [halfDiv_remainder d B C t N⁻¹ ht]
  refine (triangle _ _).trans ?_
  have hn : 0 ≤ N⁻¹ := inv_nonneg.mpr (zero_le_one.trans hN)
  rw [hom _ (pow_nonneg hn 2), hom _ (pow_nonneg hn 4), mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hn (inv_le_one_of_one_le₀ hN) (by decide : 2 ≤ 4))
    (nonneg _)) _

end NavierStokes.Stress
