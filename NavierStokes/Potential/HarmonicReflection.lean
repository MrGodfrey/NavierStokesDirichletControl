module

public import NavierStokes.Potential.HarmonicSecond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A polynomial comparison function on a half ball

Subtract the reflected function across a coordinate hyperplane. The
difference vanishes on the flat face. On the spherical face twice the
supremum controls it. The comparison polynomial matches these inequalities
and has strictly negative Laplacian.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} (i j : Fin d)

theorem axis_coord : axis j i = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.single]

theorem norm_axis : ‖axis j‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

theorem inner_axis (x : Point d) : ⟪x, axis j⟫ = x j := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem norm_axis_shift (x : Point d) (t : ℝ) :
    ‖x + t • axis j‖ ^ 2 = ‖x‖ ^ 2 + 2 * x j * t + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, inner_axis, norm_smul, norm_axis, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

def mirror (x : Point d) : Point d := x - (2 * x i) • axis i

theorem mirror_continuous : Continuous (mirror i) := by
  unfold mirror
  fun_prop

theorem mirror_norm (x : Point d) : ‖mirror i x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mirror, sub_eq_add_neg, ← neg_smul, norm_axis_shift]
  ring

def flipSign : ℝ := if i = j then -1 else 1

theorem flipSign_sq : flipSign i j ^ 2 = 1 := by
  unfold flipSign
  split <;> norm_num

theorem mirror_shift (x : Point d) (t : ℝ) :
    mirror i (x + t • axis j) = mirror i x + (flipSign i j * t) • axis j := by
  simp only [mirror, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis_coord, flipSign]
  split
  · subst j
    module
  · simp only [mul_zero, add_zero, one_mul]
    abel

def barrier (r : ℝ) (x : Point d) : ℝ :=
  ‖x‖ ^ 2 + (d + 1 : ℝ) * (r - x i) * x i

def barrierFirst (r : ℝ) (x : Point d) : ℝ :=
  2 * x j + (d + 1 : ℝ) * (r - 2 * x i) * axis j i

def barrierSecond : ℝ := 2 * (1 - (d + 1 : ℝ) * (axis j i) ^ 2)

theorem barrier_jet (r : ℝ) (x : Point d) :
    TwiceAtZero (fun t => barrier i r (x + t • axis j)) (barrierFirst i j r x)
      (barrierSecond i j) := by
  unfold barrierSecond
  convert TwiceAtZero.quadratic (barrier i r x) (barrierFirst i j r x)
    (1 - (d + 1 : ℝ) * (axis j i) ^ 2) using 1
  funext t
  simp only [barrier, barrierFirst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    norm_axis_shift]
  ring

theorem barrier_laplacian : ∑ j, barrierSecond i j = -2 := by
  simp only [barrierSecond, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, axis_coord]
  simp [ite_pow]

theorem barrier_nonneg (r : ℝ) (x : Point d) (hx : ‖x‖ ≤ r) (hx' : 0 ≤ x i) :
    ‖x‖ ^ 2 ≤ barrier i r x := by
  have hle : x i ≤ r := (le_abs_self _).trans ((PiLp.norm_apply_le x i).trans hx)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) hx')

theorem barrier_continuous (r : ℝ) : Continuous (barrier i r) := by
  unfold barrier
  fun_prop

end NavierStokes.Potential
