module

public import NavierStokes.Stress.RigidFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The actual horizontal rigid motions of the fluid

A parameter p has coordinates (b₁,b₂,λ). When λ is nonzero the trajectory
through x is written in terms of its initial velocity and a quarter turn.
This expression works even at a fixed point of the rotation.
-/

@[expose] public section

namespace NavierStokes.Stress.External.Rigid

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

def turn : Point 3 →L[ℝ] Point 3 :=
  (EuclideanSpace.proj 0).smulRight (axis 1) - (EuclideanSpace.proj 1).smulRight (axis 0)

def base (p : Point 3) : Point 3 := p 0 • axis 0 + p 1 • axis 1

def field (p : Point 3) : C(Point 3, Point 3) :=
  ⟨fun x => base p + p 2 • turn x, continuous_const.add ((continuous_const (y := p 2)).smul turn.continuous)⟩

theorem field_apply (p x : Point 3) : field p x =
    (p 0 - p 2 * x 1) • axis 0 + (p 1 + p 2 * x 0) • axis 1 := by
  change p 0 • (axis 0 : Point 3) + p 1 • axis 1 + p 2 • (x 0 • axis 1 - x 1 • axis 0) = _
  rw [smul_sub, sub_smul, add_smul, mul_smul, mul_smul]
  abel

theorem field_deriv (p x : Point 3) :
    HasFDerivAt (field p) (p 2 • turn) x :=
  (turn.hasFDerivAt.const_smul (p 2)).const_add (base p)

theorem height_independent (p x : Point 3) : fderiv ℝ (field p) x (axis 2) = 0 := by
  rw [(field_deriv p x).fderiv]
  change p 2 • ((axis 2 : Point 3) 0 • axis 1 - (axis 2 : Point 3) 1 • axis 0) = (0 : Point 3)
  simp [axis, EuclideanSpace.single]

theorem skew (p x y : Point 3) : ⟪x-y,field p x-field p y⟫ = 0 := by
  rw [field_apply, field_apply, inner_sub_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  simp [axis, EuclideanSpace.inner_single_right]
  ring

theorem turn_sq (p x : Point 3) : turn (turn (field p x)) = -field p x := by
  have h0 : turn (axis 0) = axis 1 := by
    change (axis 0 : Point 3) 0 • axis 1 - (axis 0 : Point 3) 1 • axis 0 = (axis 1 : Point 3)
    simp [axis, EuclideanSpace.single]
  have h1 : turn (axis 1) = -axis 0 := by
    change (axis 1 : Point 3) 0 • axis 1 - (axis 1 : Point 3) 1 • axis 0 = -(axis 0 : Point 3)
    simp [axis, EuclideanSpace.single]
  simp [field_apply, h0, h1, map_add, map_smul, add_comm]

def orbit (p x : Point 3) (t : ℝ) : Point 3 :=
  x + (Real.sin (p 2 * t) / p 2) • field p x +
    ((1 - Real.cos (p 2 * t)) / p 2) • turn (field p x)

theorem orbit_zero (p x : Point 3) : orbit p x 0 = x := by simp [orbit]

theorem orbit_returns (p x : Point 3) (hp : p 2 ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ orbit p x T = x := by
  rcases lt_or_gt_of_ne hp with h|h
  · refine ⟨-(2*Real.pi) / p 2, div_pos_of_neg_of_neg (by simpa using Real.pi_pos) h, ?_⟩
    simp [orbit, mul_div_cancel₀ _ hp, Real.sin_two_pi, Real.cos_two_pi]
  · refine ⟨2*Real.pi / p 2, div_pos (by positivity) h, ?_⟩
    simp [orbit, mul_div_cancel₀ _ hp, Real.sin_two_pi, Real.cos_two_pi]

theorem orbit_deriv (p x : Point 3) (hp : p 2 ≠ 0) (t : ℝ) :
    HasDerivAt (orbit p x) (field p (orbit p x t)) t := by
  have ht : HasDerivAt (fun s => p 2 * s) (p 2) t := by
    simpa using (hasDerivAt_id' t).const_mul (p 2)
  have ha := (ht.sin.div_const (p 2)).smul_const (field p x)
  have hb := ((ht.cos.const_sub 1).div_const (p 2)).smul_const (turn (field p x))
  have hd := (ha.const_add x).add hb
  rw [mul_div_cancel_right₀ _ hp, neg_mul, neg_neg, mul_div_cancel_right₀ _ hp] at hd
  have he : field p (orbit p x t) = Real.cos (p 2 * t) • field p x +
      Real.sin (p 2 * t) • turn (field p x) := by
    change base p + p 2 • turn (orbit p x t) = _
    rw [orbit, map_add, map_add, map_smul, map_smul, turn_sq, smul_add, smul_add,
      ← mul_smul, ← mul_smul, mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp]
    rw [← add_assoc, ← add_assoc, show base p + p 2 • turn x = field p x from rfl,
      smul_neg, sub_smul, one_smul]
    abel
  rw [he]
  exact hd

variable {D : Domain 3}

theorem tangent_of_no_positive (p : Point 3)
    (hn : ∀ y, normalSpeed D (field p) y ≤ 0) : p ∈ tangentMotions D field := by
  have hi (y) (hy : y ∈ frontier D.carrier) : ⟪D.normal y,field p y⟫ ≤ 0 :=
    hn ⟨y,hy⟩
  intro y
  by_cases hp : p 2 = 0
  · have he (x : Point 3) : field p x = base p := by
      change base p + p 2 • turn x = _
      rw [hp, zero_smul, add_zero]
    have hz := translation_zero (D := D) (base p) (fun x hx => by rw [← he x]; exact hi x hx)
    change ⟪D.normal y.val,field p y.val⟫ = 0
    rw [he,hz,inner_zero_right]
  obtain ⟨T,ht,hr⟩ := orbit_returns p y.val hp
  exact tangent_at_return (field p) (skew p) hi y.property
    (orbit_zero p y.val) (orbit_deriv p y.val hp) ht hr

theorem positive_point (p : Point 3) (hp : p ∉ tangentMotions D field) :
    ∃ y, 0 < normalSpeed D (field p) y := by
  by_contra! hn
  exact hp (tangent_of_no_positive p hn)

end
end NavierStokes.Stress.External.Rigid
