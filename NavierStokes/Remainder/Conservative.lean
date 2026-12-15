module

public import NavierStokes.Remainder.Fast
public import NavierStokes.Strong.Reference
public import NavierStokes.Spaces.ConvectionDual
import Mathlib.Tactic.Positivity

/-!
# The advective nonlinearity satisfies both remainder estimates

The skew identity only requires the graph velocity. The dual bound uses the continuous trilinear form.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Strong

theorem Realizes.conservative {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    (h : Realizes D hd N) {C : ℝ} (hC : (d : ℝ) * ‖D.VEmbedFour hd‖ ^ 2 ≤ C) :
    Remainder.Conservative (V := D.VGraph) (H := D.Velocity) D.VEmbed N C := by
  constructor
  · intro v q he
    rw [real_inner_comm, h, he]
    exact D.trilinear_diag hd v v
  · intro v q he z
    rw [real_inner_comm, h, he, ← Real.norm_eq_abs]
    refine ((D.trilinear hd v v).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((D.trilinear_dual_le hd v v).trans ?_) (norm_nonneg _))
    rw [mul_assoc, ← sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((D.VEmbedFour hd).le_opNorm v) _) (by positivity)

end NavierStokes.Strong
