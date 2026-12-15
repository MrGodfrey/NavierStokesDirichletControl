module

public import NavierStokes.Potential.WallRegular
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Local coordinates for motions tangent to the wall

An interior chart is the identity on the fluid, with zero normal.
Both kinds of charts preserve membership in the fluid when the
coordinate displacement is perpendicular to the selected normal.
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x n : Point d}

structure WallChart (D : Domain d) (x n : Point d) where
  e : OpenPartialHomeomorph (Point d) (Point d)
  center : x ∈ e.source
  derivative : HasFDerivAt e (ContinuousLinearMap.id ℝ _) x
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_inv : ContDiffOn ℝ ∞ e.symm e.target
  unit : n = 0 ∨ ‖n‖ = 1
  level : ∀ y ∈ e.source, ∀ z ∈ e.source, ⟪n, e y⟫ = ⟪n, e z⟫ →
    (y ∈ D.carrier ↔ z ∈ D.carrier)

def interiorWallChart (hx : x ∈ D.carrier) : D.WallChart x 0 where
  e := OpenPartialHomeomorph.ofSet D.carrier D.isOpen
  center := hx
  derivative := hasFDerivAt_id x
  smooth := contDiffOn_id
  smooth_inv := contDiffOn_id
  unit := Or.inl rfl
  level _ hy _ hz _ := ⟨fun _ => hz, fun _ => hy⟩

def FlatChart.toWallChart (e : D.FlatChart x) (hx : x ∈ frontier D.carrier) :
    D.WallChart x (D.normal x) where
  e := e.e
  center := e.center
  derivative := e.derivative
  smooth := e.smooth
  smooth_inv := e.smooth_inv
  unit := Or.inr (D.normal_unit hx)
  level y hy z hz he := by rw [e.inside y hy, e.inside z hz, he]

def wallProjection (n : Point d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n

theorem wallProjection_apply (n v : Point d) :
    wallProjection n v = v - ⟪n, v⟫ • n := rfl

theorem wallProjection_orthogonal (hn : n = 0 ∨ ‖n‖ = 1) (v : Point d) :
    ⟪n, wallProjection n v⟫ = 0 := by
  rcases hn with rfl | h
  · exact inner_zero_left _
  rw [wallProjection_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h, one_pow, mul_one, sub_self]

/-- Choose a cutoff supported strictly inside the given neighborhood. -/
theorem wall_bump {U : Set (Point d)} (hu : U ∈ 𝓝 x) :
    ∃ f : Point d → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ y in 𝓝 x, f y = 1) ∧
      ∃ K : Set (Point d), IsCompact K ∧ K ⊆ U ∧ ∀ y ∉ K, f y = 0 := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b, b.contDiff, b.eventuallyEq_one, closedBall x r, isCompact_closedBall _ _, hs,
    fun y hy => b.zero_of_le_dist ?_⟩
  exact (lt_of_not_ge (fun h => hy (mem_closedBall.mpr h))).le

/-- A globally smooth parameter cutoff, identically the identity near zero. -/
theorem wall_parameter_cut {U : Set (Point d)} (hu : U ∈ 𝓝 0) :
    ∃ f : Point d → Point d, ContDiff ℝ ∞ f ∧ (∀ᶠ p in 𝓝 0, f p = p) ∧ ∀ p, f p ∈ U := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let b : ContDiffBump (0 : Point d) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun p => b p • p, b.contDiff.smul contDiff_id, ?_, fun p => hs ?_⟩
  · filter_upwards [b.eventuallyEq_one] with p hp
    change b p = 1 at hp
    rw [hp, one_smul]
  · rw [mem_closedBall_zero_iff]
    change ‖b p • p‖ ≤ r
    rcases le_total ‖p‖ r with hp | hp
    · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hp
    · rw [b.zero_of_le_dist (x := p) (by rw [dist_zero_right]; exact hp), zero_smul, norm_zero]
      exact hr.le

end NavierStokes.Domain
