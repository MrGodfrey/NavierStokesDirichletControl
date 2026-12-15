module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two signs of the axial torque

Algebraic calculation for lines 3130–3182. V models real smooth traces,
B the real surface L² pairing, L the surface Laplacian, K differentiation
along the rotation, and G the space of square integrable surface gradients.
The real and imaginary parts of a complex trace are stored as a pair.
-/

@[expose] public section

namespace NavierStokes.Stress.Torque

noncomputable section

open scoped ComplexConjugate

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup G]

structure Surface (V G : Type*) [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup G] where
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  L : V →ₗ[ℝ] V
  K : V →ₗ[ℝ] V
  grad : V → G
  symm : ∀ x y, B x y = B y x
  definite : ∀ x, B x x = 0 → x = 0
  selfAdj : ∀ x y, B (L x) y = B x (L y)
  skew : ∀ x y, B x (K y) = -B (K x) y
  commute : ∀ x, K (L x) = L (K x)
  green : ∀ x, B (L x) x = -‖grad x‖ ^ 2
  tangent : ∀ x, grad x = 0 → K x = 0

/-- Positive-frequency boundary layer root, with d = √(2n). -/
def denom (n : ℕ) : ℝ := Real.sqrt (2 * (n : ℝ))

def mu (n : ℕ) : ℂ := ⟨denom n / 2, denom n / 2⟩

theorem denom_pos {n : ℕ} (hn : 0 < n) : 0 < denom n := by
  unfold denom
  positivity

theorem mu_spec {n : ℕ} (hn : 0 < n) : mu n ^ 2 = Complex.I * n ∧ 0 < (mu n).re := by
  have hd : denom n ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  refine ⟨?_, half_pos (denom_pos hn)⟩
  apply Complex.ext <;> simp [mu, pow_two]
  nlinarith only [hd]

theorem mu_inv {n : ℕ} (hn : 0 < n) :
    (mu n)⁻¹ = (1 - Complex.I) / (denom n : ℂ) := by
  have hd := (denom_pos hn).ne'
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext <;> simp [mu, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
    field_simp <;> ring

namespace Surface

variable (S : Surface V G)

/-- The mixed real form, corresponding to ∫ (Lx)(Ky). -/
def mixed (x y : V) : ℝ := S.B (S.L x) (S.K y)

theorem mixed_skew (x y : V) : S.mixed x y = -S.mixed y x := by
  unfold mixed
  rw [S.skew, S.commute, S.selfAdj, S.symm (S.K x)]

theorem mixed_diag (x : V) : S.mixed x x = 0 := by
  linarith only [S.mixed_skew x x]

/-- Integral of (Lφ) times the complex conjugate of Kφ. -/
def spinIntegral (z : V × V) : ℂ :=
  ⟨S.mixed z.1 z.1 + S.mixed z.2 z.2, S.mixed z.2 z.1 - S.mixed z.1 z.2⟩

theorem spin_pure (z : V × V) : (S.spinIntegral z).re = 0 := by
  simp [spinIntegral, mixed_diag]

theorem spin_conjugate (z : V × V) : S.spinIntegral z = -conj (S.spinIntegral z) := by
  apply Complex.ext <;> simp [spin_pure]

theorem spin_real (x : V) : S.spinIntegral (x, 0) = 0 := by
  apply Complex.ext
  · exact S.spin_pure _
  · simp [spinIntegral, mixed]

/-- A zero gradient would force K²x=0. Skew adjointness then gives Kx=0
without any global connectedness assumption on the surface. -/
theorem gradient_pos (x : V) (hx : S.K x ≠ 0) : 0 < ‖S.grad (S.K x)‖ ^ 2 := by
  have hg : S.grad (S.K x) ≠ 0 := by
    intro h
    apply hx
    apply S.definite
    have he := S.skew x (S.K x)
    rw [S.tangent _ h, map_zero] at he
    exact neg_eq_zero.mp he.symm
  exact pow_pos (norm_pos_iff.mpr hg) _

/-- With sign a=1 or a=-1 this is φ₀ ± i Kφ₀. -/
def mode (x : V) (a : ℝ) : V × V := (x, a • S.K x)

theorem spin_mode (x : V) (a : ℝ) :
    S.spinIntegral (S.mode x a) = ((-2 * a * ‖S.grad (S.K x)‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [spin_pure, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  · simp only [spinIntegral, mode, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [S.mixed_skew x (a • S.K x)]
    simp only [mixed, map_smul, LinearMap.smul_apply, smul_eq_mul, S.green]
    ring

/-- The scalar expression on the right side of eq:spin. -/
def torque (n : ℕ) (z : V × V) : ℝ :=
  -(1 / 2 : ℝ) * ((mu n)⁻¹ * S.spinIntegral z).re

theorem torque_real (n : ℕ) (x : V) : S.torque n (x, 0) = 0 := by
  simp [torque, spin_real]

theorem torque_mode {n : ℕ} (hn : 0 < n) (x : V) (a : ℝ) :
    S.torque n (S.mode x a) = a * ‖S.grad (S.K x)‖ ^ 2 / denom n := by
  rw [torque, mu_inv hn, spin_mode]
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]
  ring

theorem torque_scale (n : ℕ) (z : V × V) (b : ℝ) :
    S.torque n (b • z) = b ^ 2 * S.torque n z := by
  simp only [torque, Complex.mul_re, spinIntegral, Prod.smul_fst, Prod.smul_snd,
    mixed, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The normalizing scalar is real and independent of slow time. -/
def unitMode (n : ℕ) (x : V) (a : ℝ) : V × V :=
  Real.sqrt (denom n / ‖S.grad (S.K x)‖ ^ 2) • S.mode x a

theorem torque_unit {n : ℕ} (hn : 0 < n) (x : V) (hx : S.K x ≠ 0) (a : ℝ) :
    S.torque n (S.unitMode n x a) = a := by
  have hd := denom_pos hn
  have hg := S.gradient_pos x hx
  have hne : ‖S.grad (S.K x)‖ ≠ 0 := fun h => by rw [h] at hg; norm_num at hg
  rw [unitMode, torque_scale, torque_mode _ hn, Real.sq_sqrt (div_pos hd hg).le]
  field_simp

end Surface
end
end NavierStokes.Stress.Torque
