module

public import NavierStokes.Observability.HeatShift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform spatial parameters in the heat Carleman estimate

All parameters are chosen using the normalized spatial factor alone.
They are independent of the interval, its length, and the solution.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W}

/-- Derivative bounds on the closed domain. -/
structure JetBounds (η : Point d → ℝ) (x : Point d) (M : ℝ) : Prop where
  slope : |dot η η x| ≤ M
  lap : |Heat.lap η x| ≤ M
  cross : |dot (dot η η) η x| ≤ M
  slopeLap : |Heat.lap (dot η η) x| ≤ M
  hess : ∀ z, |Heat.hess η x z z| ≤ M * ‖z‖ ^ 2

/-- Fixed constants M ≥ 1, 0 < m ≤ 1. Here m bounds the squared slope
off W from below. It is unrelated to the exponent convention m = 8. -/
structure SpatialBounds (F : D.SpatialWeight W) where
  M : ℝ
  m : ℝ
  large : 1 ≤ M
  small : m ∈ Ioc 0 1
  bounds : ∀ x ∈ closure D.carrier, JetBounds F.f x M
  away : ∀ x ∈ closure D.carrier \ W, m ≤ dot F.f F.f x

private theorem jet_bounds {η : Point d → ℝ} (D : Domain d) (hη : ContDiff ℝ ∞ η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ closure D.carrier, JetBounds η x M := by
  let R := fun x => 1 + |dot η η x| + |lap η x| + |dot (dot η η) η x| +
    |lap (dot η η) x| + ‖fderiv ℝ (gradient η) x‖
  have hg := dot_smooth hη hη
  have hR : Continuous R := by
    have h₁ := hg.continuous
    have h₂ := (lap_smooth hη).continuous
    have h₃ := (dot_smooth hg hη).continuous
    have h₄ := (lap_smooth hg).continuous
    have h₅ := (grad_smooth hη).continuous_fderiv (by simp)
    unfold R
    fun_prop
  obtain ⟨C,hC⟩ := D.compact_closure.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun x hx => ?_⟩
  have h := (Real.le_norm_self _).trans ((hC x hx).trans (le_max_right 1 _))
  have h₁ := abs_nonneg (dot η η x)
  have h₂ := abs_nonneg (lap η x)
  have h₃ := abs_nonneg (dot (dot η η) η x)
  have h₄ := abs_nonneg (lap (dot η η) x)
  have h₅ := norm_nonneg (fderiv ℝ (gradient η) x)
  unfold R at h
  refine ⟨by linarith,by linarith,by linarith,by linarith,fun z => ?_⟩
  have hd : ‖fderiv ℝ (gradient η) x‖ ≤ max 1 C := by linarith
  rw [sq,← mul_assoc,hess]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (((fderiv ℝ (gradient η) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _))

theorem spatialBounds_exists (F : D.SpatialWeight W) : Nonempty (SpatialBounds F) := by
  obtain ⟨M,hM,h⟩ := jet_bounds D F.smooth
  obtain ⟨c,hc,hc'⟩ := F.lower
  refine ⟨M,min 1 (c^2),hM,⟨lt_min one_pos (sq_pos_of_pos hc),min_le_left _ _⟩,h,?_⟩
  intro x hx
  rw [dot_self]
  exact (min_le_right _ _).trans (pow_le_pow_left₀ hc.le (hc' _ hx) 2)

namespace SpatialBounds

variable (B : SpatialBounds F) {L : ℝ}

/-- Positive gradient shift used for all times. -/
def δ := B.m^2 / (44 * B.M)

theorem δ_mem : B.δ ∈ Ioc 0 1 := by
  have hm := B.small
  have hM := B.large
  have hm' := hm.1
  have hM' := zero_lt_one.trans_le hM
  exact ⟨div_pos (sq_pos_of_pos hm') (by positivity), (div_le_one (by positivity)).mpr
    (by nlinarith [hm.2])⟩

theorem δ_eq : 44 * B.δ * B.M = B.m^2 := by
  have hM := zero_lt_one.trans_le B.large
  unfold δ
  field_simp

/-- Lower bound for the Carleman parameter λ. -/
def threshold := max 8 (6 * B.M / B.δ)

theorem threshold_large (h : B.threshold ≤ L) : 8 ≤ L := (le_max_left _ _).trans h

theorem threshold_shift (h : B.threshold ≤ L) : 6 * B.M ≤ L * B.δ :=
  (div_le_iff₀ B.δ_mem.1).mp ((le_max_right _ _).trans h)

theorem threshold_mass (h : B.threshold ≤ L) :
    82 * B.M^2 + 22 * B.δ * L * B.M ≤ B.m^2 * L := by
  rw [← B.δ_eq]
  have H := mul_le_mul_of_nonneg_right (B.threshold_shift h) (zero_le_one.trans B.large)
  linarith only [H,sq_nonneg B.M]

end SpatialBounds

end NavierStokes.Observability.Heat
