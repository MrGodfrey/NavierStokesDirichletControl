module

public import NavierStokes.Energy.Smoothing
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fast phase cancellation in the derivative of the modified energy

The fast coefficient is the angular derivative of the matrix primitive.
The slow coefficient is its time derivative at fixed angle. The last estimate
subtracts the full unsmoothed strain, exactly as needed when the equation for
the Galerkin velocity is tested against the velocity and the correction test.
-/

@[expose] public section

noncomputable section

namespace NavierStokes.Energy

open scoped RealInnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Differentiate the primitive along the physical time path. -/
theorem hasDerivAt_fastPhase {t ω : ℝ} {P : ℝ × ℝ → (H →L[ℝ] H)}
    {dP : (ℝ × ℝ) →L[ℝ] (H →L[ℝ] H)} (hP : HasFDerivAt P dP (t, ω * t)) :
    HasDerivAt (fun s => P (s, ω * s)) (dP (1, 0) + ω • dP (0, 1)) t := by
  have hp := (hasDerivAt_id' t).prodMk (hasDerivAt_const_mul ω)
  have he : ((1, ω) : ℝ × ℝ) = (1, 0) + ω • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  refine (hP.comp_hasDerivAt t hp).congr_deriv ?_
  rw [he, map_add, map_smul]

/-- Standard amplitude and angular speed in (eq:corrected). -/
theorem phase_scale_sq {δ : ℝ} (hδ : 0 < δ) :
    1 * δ * (δ ^ 2)⁻¹ = δ⁻¹ := by
  apply mul_left_cancel₀ hδ.ne'
  rw [mul_inv_cancel₀ hδ.ne', ← mul_assoc, one_mul, ← sq, mul_inv_cancel₀ (pow_ne_zero _ hδ.ne')]

/-- Faster phase in the three-dimensional scalar-control argument. -/
theorem phase_scale_fourth {δ : ℝ} (hδ : 0 < δ) :
    δ ^ 2 * δ * (δ ^ 4)⁻¹ = δ⁻¹ := by
  apply mul_left_cancel₀ hδ.ne'
  rw [mul_inv_cancel₀ hδ.ne', ← mul_assoc, show δ * (δ ^ 2 * δ) = δ ^ 4 by ring,
    mul_inv_cancel₀ (pow_ne_zero _ hδ.ne')]

variable (M : Submodule ℝ (WithLp 2 (H × F))) [CompleteSpace M]
variable {δ τ ω t : ℝ} {w : ℝ → H} {z : H} {B : ℝ → (H →L[ℝ] H)} {R A : H →L[ℝ] H}

/-- Time differentiation gives precisely the pairing with the graph-based
test, the low-mode fast strain and the slow time derivative. -/
theorem hasDerivAt_modifiedEnergy (hw : HasDerivAt w z t)
    (hB : HasDerivAt B (R + ω • A) t) (hs : (B t).toLinearMap.IsSymmetric)
    (hω : τ * δ * ω = δ⁻¹) :
    HasDerivAt (fun s => modifiedEnergy M (τ * δ) (B s) (w s))
      (⟪z, w t + correctionTest M δ τ (B t) (w t)⟫ +
        δ⁻¹ * ⟪A (smoothing M (w t)), smoothing M (w t)⟫ +
        τ * δ * ⟪R (smoothing M (w t)), smoothing M (w t)⟫) t := by
  let v := smoothing M (w t)
  let y := smoothing M z
  have hv : HasDerivAt (fun s => smoothing M (w s)) y t :=
    (smoothing M).hasFDerivAt.comp_hasDerivAt t hw
  have hBv : HasDerivAt (fun s => B s (smoothing M (w s)))
      ((R v + ω • A v) + B t y) t := hB.clm_apply hv
  have he : HasDerivAt (fun s => modifiedEnergy M (τ * δ) (B s) (w s))
      (2 * ⟪w t, z⟫ / 2 + τ * δ * (⟪B t v, y⟫ + ⟪(R v + ω • A v) + B t y, v⟫)) t :=
    (hw.norm_sq.div_const 2).add ((HasDerivAt.inner ℝ hBv hv).const_mul (τ * δ))
  have hsym : ⟪B t y, v⟫ = ⟪y, B t v⟫ := hs y v
  apply he.congr_deriv
  rw [inner_add_right, inner_correctionTest, inner_add_left, inner_add_left,
    real_inner_smul_left, hsym, real_inner_comm y (B t v), real_inner_comm z (w t)]
  change _ = ⟪z, w t⟫ + 2 * τ * δ * ⟪y, B t v⟫ + δ⁻¹ * ⟪A v, v⟫ +
    τ * δ * ⟪R v, v⟫
  rw [← hω]
  ring

/-- The large strain cancels up to a product of the two velocity norms.
The slow derivative costs only the correction amplitude. -/
theorem modifiedEnergy_cancellation (hδ : 0 < δ) (hw : HasDerivAt w z t)
    (hB : HasDerivAt B (R + ω • A) t) (hs : (B t).toLinearMap.IsSymmetric)
    (hω : τ * δ * ω = δ⁻¹) {g : F} (hg : WithLp.toLp 2 (w t, δ • g) ∈ M) :
    |deriv (fun s => modifiedEnergy M (τ * δ) (B s) (w s)) t -
      (⟪z, w t + correctionTest M δ τ (B t) (w t)⟫ + δ⁻¹ * ⟪A (w t), w t⟫)| ≤
      2 * ‖A‖ * ‖g‖ * ‖w t‖ + |τ * δ| * ‖R‖ * ‖w t‖ ^ 2 := by
  rw [(hasDerivAt_modifiedEnergy M hw hB hs hω).deriv]
  let v := smoothing M (w t)
  calc
    _ = |-(δ⁻¹ * (⟪A (w t), w t⟫ - ⟪A v, v⟫)) + τ * δ * ⟪R v, v⟫| := by
      dsimp only [v]
      congr 1
      ring
    _ ≤ |-(δ⁻¹ * (⟪A (w t), w t⟫ - ⟪A v, v⟫))| + |τ * δ * ⟪R v, v⟫| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      exact add_le_add (strain_le M hδ hg A) (abs_correction_le M (τ * δ) R (w t))

end NavierStokes.Energy
