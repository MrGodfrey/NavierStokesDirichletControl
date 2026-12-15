module

public import NavierStokes.Spaces.ConvectionSkew
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convection as a dual-valued function of L⁴ fields

On physical fields cancellation puts the only derivative on the test.
Consequently strong L⁴ convergence suffices for strong dual convergence.
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- The distributional divergence of the flux, paired with zero-trace
test fields. Its sign is chosen to agree with the convective form. -/
def fluxDual (a b : D.VelocityFour) : D.VDual :=
  -((D.mixedTrilinear a).flip b).comp
    ((WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).comp D.VGraph.subtypeL)

theorem fluxDual_apply (a b : D.VelocityFour) (v : D.VGraph) :
    D.fluxDual a b v = -D.mixedTrilinear a v.val.snd b :=
  rfl

theorem fluxDual_le (a b : D.VelocityFour) :
    ‖D.fluxDual a b‖ ≤ (d : ℝ) * ‖a‖ * ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [D.fluxDual_apply, norm_neg, Real.norm_eq_abs]
  refine (D.mixedTrilinear_le a v.val.snd b).trans ?_
  rw [mul_right_comm ((d : ℝ) * ‖a‖)]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le D.Velocity v.val) (by positivity)

theorem fluxDual_sub_le (a b x y : D.VelocityFour) :
    ‖D.fluxDual a b - D.fluxDual x y‖ ≤
      (d : ℝ) * ‖a - x‖ * ‖b‖ + (d : ℝ) * ‖x‖ * ‖b - y‖ := by
  have he : D.fluxDual a b - D.fluxDual x y =
      D.fluxDual (a - x) b + D.fluxDual x (b - y) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [sub_apply, add_apply, D.fluxDual_apply, map_sub]
    ring
  rw [he]
  exact (norm_add_le (D.fluxDual (a - x) b) (D.fluxDual x (b - y))).trans
    (add_le_add (D.fluxDual_le (a - x) b) (D.fluxDual_le x (b - y)))

theorem fluxDual_diff_le (a b : D.VelocityFour) :
    ‖D.fluxDual a a - D.fluxDual b b‖ ≤ (d : ℝ) * (‖a‖ + ‖b‖) * ‖a - b‖ :=
  (D.fluxDual_sub_le a a b b).trans_eq (by ring)

theorem fluxDual_tendsto {ι : Type*} {l : Filter ι} {u v : ι → D.VelocityFour}
    {a b : D.VelocityFour} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => D.fluxDual (u i) (v i)) l (𝓝 (D.fluxDual a b)) := by
  apply (tendsto_iff_norm_sub_tendsto_zero (f := fun i => D.fluxDual (u i) (v i))
    (b := D.fluxDual a b)).mpr
  refine squeeze_zero (fun i => norm_nonneg (D.fluxDual (u i) (v i) - D.fluxDual a b))
    (fun i => D.fluxDual_sub_le (u i) (v i) a b) ?_
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp hv
  simpa only [mul_zero, zero_mul, add_zero] using
    (((tendsto_const_nhds (x := (d : ℝ))).mul h₁).mul hv.norm).add
      ((tendsto_const_nhds (x := (d : ℝ) * ‖a‖)).mul h₂)

variable (hd : d = 2 ∨ d = 3)

theorem trilinear_eq_fluxDual (u v : D.VGraph) :
    D.trilinear hd u v = D.fluxDual (D.VEmbedFour hd u) (D.VEmbedFour hd v) := by
  apply ContinuousLinearMap.ext
  intro w
  rw [D.fluxDual_apply]
  exact D.trilinear_skew hd u v w

theorem trilinear_dual_le (u v : D.VGraph) :
    ‖D.trilinear hd u v‖ ≤ (d : ℝ) * ‖D.VEmbedFour hd u‖ * ‖D.VEmbedFour hd v‖ := by
  rw [D.trilinear_eq_fluxDual]
  exact D.fluxDual_le _ _

theorem trilinear_dual_diff_le (u v : D.VGraph) :
    ‖D.trilinear hd u u - D.trilinear hd v v‖ ≤
      (d : ℝ) * (‖D.VEmbedFour hd u‖ + ‖D.VEmbedFour hd v‖) * ‖D.VEmbedFour hd (u - v)‖ := by
  rw [D.trilinear_eq_fluxDual, D.trilinear_eq_fluxDual, map_sub]
  exact D.fluxDual_diff_le _ _

theorem trilinear_dual_tendsto {ι : Type*} {l : Filter ι} {u v : ι → D.VGraph}
    {a b : D.VelocityFour} (hu : Tendsto (fun i => D.VEmbedFour hd (u i)) l (𝓝 a))
    (hv : Tendsto (fun i => D.VEmbedFour hd (v i)) l (𝓝 b)) :
    Tendsto (fun i => D.trilinear hd (u i) (v i)) l (𝓝 (D.fluxDual a b)) := by
  simp only [D.trilinear_eq_fluxDual]
  exact D.fluxDual_tendsto hu hv

end NavierStokes.Domain
