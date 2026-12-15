module

public import NavierStokes.Energy.GalerkinODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Time-dependent quadratic evolution

The linear part may include viscosity. A one-sided bound suffices, so
the energy estimate need not depend on the norm of the stiffness matrix.
The translation formula also works for a merely continuous prescribed path.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace NNReal

namespace NavierStokes.Energy.Galerkin

/-- The three coefficients of a time-dependent quadratic vector field. -/
structure Dynamics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  force : ℝ → E
  linear : ℝ → E →L[ℝ] E
  quad : ℝ → E →L[ℝ] E →L[ℝ] E

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {P : Dynamics E}

def field (P : Dynamics E) (t : ℝ) (x : E) : E :=
  P.force t + P.linear t x + P.quad t x x

structure Regular (P : Dynamics E) (a b : ℝ) : Prop where
  force : ContinuousOn P.force (Icc a b)
  linear : ContinuousOn P.linear (Icc a b)
  quad : ContinuousOn P.quad (Icc a b)

/-- Convective cancellation in the finite-dimensional energy identity. -/
def Cancel (P : Dynamics E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x, ⟪x, P.quad t x x⟫ = 0

theorem Regular.path (h : P.Regular a b) {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t => P.field t (u t)) (Icc a b) :=
  (h.force.add (h.linear.clm_apply hu)).add ((h.quad.clm_apply hu).clm_apply hu)

/-- Lipschitz constant on the radius-`R` ball. -/
theorem lipschitz (P : Dynamics E) (t : ℝ) {R L Q : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hQ : 0 ≤ Q) (hlin : ‖P.linear t‖ ≤ L) (hquad : ‖P.quad t‖ ≤ Q) :
    LipschitzOnWith ⟨L + 2 * Q * R, by positivity⟩ (P.field t) (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [mem_closedBall_zero_iff] at hx hy
  rw [dist_eq_norm, dist_eq_norm]
  have he : P.field t x - P.field t y =
      P.linear t (x - y) + P.quad t x (x - y) + P.quad t (x - y) y := by
    simp only [field, map_sub, sub_apply]
    abel
  rw [he]
  have h₁ := (P.linear t).le_opNorm (x - y) |>.trans
    (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))
  have h₂ := (P.quad t).le_opNorm₂ x (x - y) |>.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hquad hx (norm_nonneg _) hQ) (norm_nonneg _))
  have h₃ := (P.quad t).le_opNorm₂ (x - y) y |>.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hquad (norm_nonneg _)) hy
      (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans (le_trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃) ?_)
  change _ ≤ (L + 2 * Q * R) * ‖x - y‖
  exact le_of_eq (by ring)

theorem Regular.localField (h : P.Regular a b) : LocalField P.field a b := by
  refine ⟨fun _ => h.path continuousOn_const, fun R hR => ?_⟩
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn h.linear
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := P.quad) h.quad
  exact ⟨⟨|L| + 2 * |Q| * R, by positivity⟩, fun t ht =>
    P.lipschitz t hR.le (abs_nonneg L) (abs_nonneg Q)
      ((hL t ht).trans (le_abs_self L)) ((hQ t ht).trans (le_abs_self Q))⟩

theorem inner_linear {T : E →L[ℝ] E} {L : ℝ} (hL : ‖T‖ ≤ L) (x : E) :
    ⟪x, T x⟫ ≤ L * ‖x‖ ^ 2 := by
  refine (real_inner_le_norm x (T x)).trans ?_
  rw [sq, ← mul_assoc, mul_comm L, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _)

/-- The one-sided bound on the linear term can be uniform over spectral cutoffs. -/
theorem growth (hc : P.Cancel a b) {L M : ℝ}
    (hL : ∀ t ∈ Icc a b, ∀ x, ⟪x, P.linear t x⟫ ≤ L * ‖x‖ ^ 2)
    (hM : ∀ t ∈ Icc a b, ‖P.force t‖ ≤ M) :
    Growth P.field a b (1 + 2 * L) (M ^ 2) := by
  intro t ht x
  rw [field, inner_add_right, inner_add_right, hc t ht x]
  have hf := (real_inner_le_norm x (P.force t)).trans
    (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg x))
  nlinarith only [hL t ht x, hf, sq_nonneg (‖x‖ - M)]

/-- Existence and uniqueness with arbitrary initial data. -/
theorem Regular.solve [CompleteSpace E] (h : P.Regular a b) (hab : a ≤ b) (x₀ : E) (hc : P.Cancel a b) :
    ∃ u, Solves P.field a b x₀ u ∧ ∀ v, Solves P.field a b x₀ v → EqOn u v (Icc a b) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn h.linear
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.force
  have hg := growth hc (fun t ht => inner_linear ((hL t ht).trans (le_abs_self _))) hM
  obtain ⟨u, hu⟩ := h.localField.solve hab x₀ hg (by positivity) (sq_nonneg _)
  exact ⟨u, hu, fun _ hv => hu.unique hv h.localField⟩

/-- Translate the state variable by a continuous path. -/
noncomputable def shift (P : Dynamics E) (z : ℝ → E) : Dynamics E where
  force t := P.field t (z t)
  linear t := P.linear t + P.quad t (z t) + (P.quad t).flip (z t)
  quad := P.quad

theorem shift_field (P : Dynamics E) (z : ℝ → E) (t : ℝ) (x : E) :
    (P.shift z).field t x = P.field t (x + z t) := by
  simp only [field, shift, map_add, add_apply, ContinuousLinearMap.flip_apply]
  abel

theorem Regular.shift (h : P.Regular a b) {z : ℝ → E} (hz : ContinuousOn z (Icc a b)) :
    (P.shift z).Regular a b := by
  have hflip : ContinuousOn (fun t => (P.quad t).flip) (Icc a b) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn h.quad
  exact ⟨h.path hz, (h.linear.add (h.quad.clm_apply hz)).add (hflip.clm_apply hz), h.quad⟩

/-- Subtract a time-independent viscous term from the drift. -/
noncomputable def viscous (P : Dynamics E) (ν : ℝ) (D : E →L[ℝ] E) : Dynamics E :=
  { P with linear := fun t => P.linear t - ν • D }

theorem viscous_field (P : Dynamics E) (ν : ℝ) (D : E →L[ℝ] E) (t : ℝ) (x : E) :
    (P.viscous ν D).field t x = P.field t x - ν • D x := by
  simp only [field, viscous, sub_apply, smul_apply]
  abel

theorem Regular.viscous (h : P.Regular a b) (ν : ℝ) (D : E →L[ℝ] E) :
    (P.viscous ν D).Regular a b :=
  ⟨h.force, h.linear.sub continuousOn_const, h.quad⟩

theorem viscous_growth (hc : P.Cancel a b) {ν L M : ℝ} (hν : 0 ≤ ν)
    {D : E →L[ℝ] E} (hD : ∀ x, 0 ≤ ⟪x, D x⟫)
    (hL : ∀ t ∈ Icc a b, ‖P.linear t‖ ≤ L) (hM : ∀ t ∈ Icc a b, ‖P.force t‖ ≤ M) :
    Growth (P.viscous ν D).field a b (1 + 2 * L) (M ^ 2) := by
  intro t ht x
  rw [viscous_field, inner_sub_right, inner_smul_right]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hν (hD x))) zero_le_two).trans
    (growth hc (fun s hs => inner_linear (hL s hs)) hM t ht x)

/-- Any initial data, including zero, yield a unique trajectory on the full
interval. Its bound is independent of the sizes of `ν`, `D` and the quadratic term. -/
theorem Regular.viscous_solve [CompleteSpace E] (h : P.Regular a b) (hab : a ≤ b)
    (x₀ : E) (hc : P.Cancel a b) {ν L M : ℝ} (hν : 0 ≤ ν)
    {D : E →L[ℝ] E} (hD : ∀ x, 0 ≤ ⟪x, D x⟫) (hL₀ : 0 ≤ L)
    (hL : ∀ t ∈ Icc a b, ‖P.linear t‖ ≤ L) (hM : ∀ t ∈ Icc a b, ‖P.force t‖ ≤ M) :
    ∃ u, Solves (P.viscous ν D).field a b x₀ u ∧
      (∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ gronwallBound (‖x₀‖ ^ 2) (1 + 2 * L) (M ^ 2) (t - a)) ∧
      ∀ v, Solves (P.viscous ν D).field a b x₀ v → EqOn u v (Icc a b) := by
  have hg := viscous_growth hc hν hD hL hM
  have hf := (h.viscous ν D).localField
  obtain ⟨u, hu⟩ := hf.solve hab x₀ hg (by positivity) (sq_nonneg _)
  exact ⟨u, hu, hu.energy hg, fun _ hv => hu.unique hv hf⟩

end Dynamics

end NavierStokes.Energy.Galerkin
