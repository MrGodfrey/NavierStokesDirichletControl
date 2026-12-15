module

public import NavierStokes.Observability.Defining
public import NavierStokes.Observability.HeatCalculus
public import NavierStokes.Spaces.Ball
public import NavierStokes.Spaces.SobolevInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform constants for a positive smooth defining function -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Domain

open Observability.Heat

variable {d : ℕ} {D : Domain d} {x : Point d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Point d → E}


variable [NeZero d]

def wallDist (D : Domain d) (x : Point d) := Metric.infDist x (frontier D.carrier)

omit [NeZero d] in
theorem continuous_wallDist (D : Domain d) : Continuous D.wallDist :=
  Metric.continuous_infDist_pt _

theorem wallDist_pos (hx : x ∈ D.carrier) : 0 < D.wallDist x := by
  apply (Metric.infDist_pos_iff_notMem_closure D.wall_patch.1).mp
  rw [isClosed_frontier.closure_eq,D.isOpen.frontier_eq]
  exact fun h => h.2 hx

theorem Defining.wall_dist_bound (F : D.Defining) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ D.carrier, F.f x ≤ L * D.wallDist x := by
  obtain ⟨R,hR⟩ := D.compact_closure.isBounded.subset_closedBall (0 : Point d)
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : Point d) R).exists_bound_of_continuousOn
    (F.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := D.compact_boundary.exists_infDist_eq_dist D.wall_patch.1 x
  have hh := (convex_closedBall (0:Point d) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => F.smooth.differentiable (by simp) z) hL
    (hR (frontier_subset_closure hy)) (hR (subset_closure hx))
  rw [F.wall _ hy,sub_zero,Real.norm_of_nonneg (F.pos _ hx).le,← dist_eq_norm,← he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) Metric.infDist_nonneg)

omit [NeZero d] in
theorem Defining.hardy_constants (F : D.Defining) :
    ∃ m L : ℝ, 0 < m ∧ ∀ x ∈ D.carrier,
      m ≤ ‖gradient F.f x‖^2 + F.f x ^ 2 ∧ lap F.f x ≤ L := by
  let g := fun x => ‖gradient F.f x‖^2 + F.f x ^ 2
  have hc : Continuous g :=
    ((grad_smooth F.smooth).continuous.norm.pow 2).add (F.smooth.continuous.pow 2)
  obtain ⟨y,hy,hmin⟩ := D.compact_closure.exists_isMinOn
    D.connected.nonempty.closure hc.continuousOn
  obtain ⟨L,hL⟩ := D.compact_closure.exists_bound_of_continuousOn
    (lap_smooth F.smooth).continuous.continuousOn
  refine ⟨g y,L,?_,fun x hx => ⟨hmin (subset_closure hx),
    (le_abs_self _).trans (hL x (subset_closure hx))⟩⟩
  by_cases h : y ∈ D.carrier
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (F.pos y h))
  have hn : gradient F.f y ≠ 0 := by
    intro hz
    apply F.wall_deriv_ne (show y ∈ frontier D.carrier by
      rw [D.isOpen.frontier_eq]; exact ⟨hy,h⟩)
    rw [← toDual_gradient,hz,map_zero]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hn)) (sq_nonneg _)

end NavierStokes.Domain
