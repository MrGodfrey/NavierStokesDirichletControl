module

public import NavierStokes.Spaces.Trace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

/-!
# Concrete domains and their controls

The defining function ‖x‖² - 1 gives a single global chart in the sense
of `Domain.charts`. The open hemisphere at any boundary point is a proper
patch, with no assumption on the shape of its edge in the definition.
-/

@[expose] public section

open Set Metric MeasureTheory InnerProductSpace Submodule
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Domain

noncomputable section

variable {d : ℕ}

theorem ball_gradient (x : Point d) :
    gradient (fun y : Point d => ‖y‖^2 - 1) x = (2 : ℝ) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1 using 1
  ext y
  simp [two_smul]

/-- The outward unit normal is given by the identity on the sphere. -/
def unitBall (d : ℕ) : Domain d where
  carrier := ball 0 1
  isOpen := isOpen_ball
  connected := (convex_ball _ _).isConnected ⟨0, mem_ball_self zero_lt_one⟩
  bounded := isBounded_ball
  normal := id
  charts := by
    intro x _
    refine ⟨univ, fun y => ‖y‖^2 - 1, isOpen_univ, mem_univ x,
      ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_⟩
    · intro y _
      rw [mem_ball, dist_zero_right, sub_neg, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg _)]
    · intro y hy
      have h : ‖y‖ = 1 := by
        simpa only [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] using hy.2
      have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
      rw [ball_gradient]
      refine ⟨by simp [h], smul_ne_zero two_ne_zero hn, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), h, mul_one,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rfl

@[simp] theorem unitBall_carrier : (unitBall d).carrier = ball 0 1 := rfl

@[simp] theorem unitBall_normal (x : Point d) : (unitBall d).normal x = x := rfl

@[simp] theorem unitBall_wall : frontier (unitBall d).carrier = sphere 0 1 :=
  frontier_ball _ one_ne_zero

def hemisphere (x : Point d) : Set (Point d) :=
  frontier (unitBall d).carrier ∩ {y | 0 < ⟪x, y⟫}

theorem ball_patches {x : Point d} (hx : ‖x‖ = 1) :
    (unitBall d).IsPatch (frontier (unitBall d).carrier) ∧
    (unitBall d).IsPatch (hemisphere x) ∧ x ∈ hemisphere x ∧
    hemisphere x ⊂ frontier (unitBall d).carrier := by
  have h : x ∈ frontier (unitBall d).carrier := by
    rw [unitBall_wall, mem_sphere_zero_iff_norm, hx]
  have hm : x ∈ hemisphere x := ⟨h, by simp [hx]⟩
  refine ⟨⟨⟨x, h⟩, univ, isOpen_univ, (inter_univ _).symm⟩,
    ⟨⟨x, hm⟩, {y | 0 < ⟪x, y⟫}, isOpen_lt continuous_const
      (continuous_const.inner continuous_id), rfl⟩, hm, inter_subset_left, ?_⟩
  intro hs
  have hn : -x ∈ frontier (unitBall d).carrier := by
    rw [unitBall_wall, mem_sphere_zero_iff_norm, norm_neg, hx]
  have hh : 0 < ⟪x, -x⟫ := (hs hn).2
  simp [inner_neg_right, hx] at hh
  exact (not_lt_of_ge zero_le_one) hh

theorem interior_ball {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (unitBall d).IsInteriorControl (ball 0 r) :=
  ⟨⟨0, mem_ball_self hr⟩, isOpen_ball, ball_subset_ball hr'⟩

theorem axis_norm (i : Fin d) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

/-- Concrete tests for the two physical dimensions. -/
theorem disk_controls :
    (unitBall 2).IsPatch (frontier (unitBall 2).carrier) ∧
    (unitBall 2).IsPatch (hemisphere (axis (0 : Fin 2))) ∧
    hemisphere (axis (0 : Fin 2)) ⊂ frontier (unitBall 2).carrier ∧
    (unitBall 2).IsInteriorControl (ball 0 (1/2)) := by
  obtain ⟨h, h', _, hs⟩ := ball_patches (axis_norm (0 : Fin 2))
  exact ⟨h, h', hs, interior_ball (by norm_num) (by norm_num)⟩

theorem ball_controls :
    (unitBall 3).IsPatch (frontier (unitBall 3).carrier) ∧
    (unitBall 3).IsPatch (hemisphere (axis (0 : Fin 3))) ∧
    hemisphere (axis (0 : Fin 3)) ⊂ frontier (unitBall 3).carrier ∧
    (unitBall 3).IsInteriorControl (ball 0 (1/2)) := by
  obtain ⟨h, h', _, hs⟩ := ball_patches (axis_norm (0 : Fin 3))
  exact ⟨h, h', hs, interior_ball (by norm_num) (by norm_num)⟩

end
end NavierStokes.Domain

/-!
## Nondegeneracy of surface measure

This part applies to every domain, not only balls. In an arbitrarily
small ball at a boundary point, choose one interior and one exterior
point. Parallel segments joining small translates of the endpoints meet
the wall. Projection onto the hyperplane perpendicular to the segments
therefore maps the patch onto a set containing an open ball.
-/

open scoped Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)}

/-- Regularity of a defining function excludes an interior slit. -/
theorem exterior_near {x : Point d} (hx : x ∈ frontier D.carrier)
    {W : Set (Point d)} (hW : W ∈ 𝓝 x) : (W ∩ (closure D.carrier)ᶜ).Nonempty := by
  obtain ⟨U, ρ, ho, hxU, hρ, hi, hb⟩ := D.charts x hx
  obtain ⟨hz, hg, _⟩ := hb x ⟨hxU, hx⟩
  have hp : ∃ y ∈ W ∩ U, 0 < ρ y := by
    by_contra hn
    have hm : IsLocalMax ρ x := by
      filter_upwards [hW, ho.mem_nhds hxU] with y hy hyU
      rw [hz]
      exact le_of_not_gt fun hy' => hn ⟨y, ⟨hy, hyU⟩, hy'⟩
    exact hg (by simp [gradient, hm.fderiv_eq_zero])
  obtain ⟨y, ⟨hy, hyU⟩, hpos⟩ := hp
  refine ⟨y, hy, ?_⟩
  intro hc
  have hne : {z | 0 < ρ z} ∈ 𝓝 y :=
    (hρ.continuousOn.continuousAt (ho.mem_nhds hyU)).preimage_mem_nhds (Ioi_mem_nhds hpos)
  obtain ⟨z, ⟨hzU, hzp⟩, hzin⟩ := mem_closure_iff_nhds.mp hc _
    (Filter.inter_mem (ho.mem_nhds hyU) hne)
  exact ((hi z hzU).mp hzin).not_ge (le_of_lt hzp)

private theorem crosses_wall {a b : Point d} (ha : a ∈ D.carrier) (hb : b ∉ closure D.carrier) :
    ∃ z ∈ segment ℝ a b, z ∈ frontier D.carrier := by
  by_contra hn
  have sub : segment ℝ a b ⊆ D.carrier ∪ (closure D.carrier)ᶜ := by
    intro z hz
    by_cases hc : z ∈ closure D.carrier
    · exact Or.inl (by
        by_contra h
        exact hn ⟨z, hz, hc, fun hi => h (interior_subset hi)⟩)
    · exact Or.inr hc
  obtain ⟨z, _, hi, ho⟩ := (convex_segment (𝕜 := ℝ) a b).isPreconnected _ _
    D.isOpen isClosed_closure.isOpen_compl sub
    ⟨a, left_mem_segment ℝ _ _, ha⟩ ⟨b, right_mem_segment ℝ _ _, hb⟩
  exact ho (subset_closure hi)

private theorem projected_patch {a b : Point d} {W : Set (Point d)}
    (hw : IsOpen W) (hc : Convex ℝ W) (ha : a ∈ W ∩ D.carrier)
    (hb : b ∈ W ∩ (closure D.carrier)ᶜ) (hΓ : frontier D.carrier ∩ W ⊆ Γ) :
    let P := (ℝ ∙ (b-a))ᗮ.orthogonalProjectionOnto
    P '' Γ ∈ 𝓝 (P a) := by
  let H := (ℝ ∙ (b-a))ᗮ
  let P := H.orthogonalProjectionOnto
  let T := fun (x : Point d) (v : H) => x + ((v - P a : H) : Point d)
  have hT (x : Point d) : Continuous (T x) :=
    continuous_const.add (continuous_subtype_val.comp (continuous_id.sub continuous_const))
  have h₁ : ∀ᶠ v in 𝓝 (P a), T a v ∈ W ∩ D.carrier :=
    (hT a).continuousAt.preimage_mem_nhds ((hw.inter D.isOpen).mem_nhds (by simpa [T] using ha))
  have h₂ : ∀ᶠ v in 𝓝 (P a), T b v ∈ W ∩ (closure D.carrier)ᶜ :=
    (hT b).continuousAt.preimage_mem_nhds ((hw.inter isClosed_closure.isOpen_compl).mem_nhds
      (by simpa [T] using hb))
  have hba : P b = P a := by
    rw [← sub_eq_zero, ← map_sub]
    exact orthogonalProjectionOnto_orthogonal_apply_eq_zero (mem_span_singleton_self _)
  change ∀ᶠ v in 𝓝 (P a), v ∈ P '' Γ
  filter_upwards [h₁, h₂] with v hv hv'
  obtain ⟨z, hz, hwall⟩ := crosses_wall hv.2 hv'.2
  refine ⟨z, hΓ ⟨hwall, hc.segment_subset hv.1 hv'.1 hz⟩, ?_⟩
  have hP (w : H) : P w = w := orthogonalProjectionOnto_mem_subspace_eq_self _
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  simp only [T, map_add, map_smul, hP, hba, add_sub_cancel]
  rw [← add_smul, hst, one_smul]

/-- Every relatively open nonempty control patch has positive area.
No connectedness condition on the wall is needed. -/
theorem IsPatch.surface_pos (hΓ : D.IsPatch Γ) : 0 < D.surface Γ := by
  obtain ⟨x, hx⟩ := hΓ.1
  obtain ⟨U, hU, he⟩ := hΓ.2
  rw [he] at hx
  obtain ⟨r, hr, hW⟩ := Metric.isOpen_iff.mp hU x hx.2
  have hn := ball_mem_nhds x hr
  obtain ⟨a, ha⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx.1) _ hn
  obtain ⟨b, hb⟩ := D.exterior_near hx.1 hn
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (by
    intro e
    exact hb.2 (e.symm ▸ subset_closure ha.2))
  let H := (ℝ ∙ (b-a))ᗮ
  let P := H.orthogonalProjectionOnto
  have hP : P '' Γ ∈ 𝓝 (P a) :=
    projected_patch isOpen_ball (convex_ball _ _) ha hb (by
      rw [he]
      exact inter_subset_inter_right _ hW)
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := Nat.eq_zero_of_le_zero h
    subst d
    exact hba (Subsingleton.elim _ _)
  let _ : Fact (Module.finrank ℝ (Point d) = (d-1)+1) :=
    ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hd]⟩
  have hdim : (Module.finrank ℝ H : ℝ) = (d : ℝ) - 1 := by
    rw [show Module.finrank ℝ H = d-1 from finrank_orthogonal_span_singleton hba,
      Nat.cast_sub hd, Nat.cast_one]
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hP
  have hp : 0 < Measure.hausdorffMeasure (Module.finrank ℝ H : ℝ) (P '' Γ) :=
    lt_of_lt_of_le (isOpen_ball.measure_pos _ ⟨P a, mem_ball_self hε⟩) (measure_mono hs)
  have him := P.lipschitzWith.hausdorffMeasure_image_le
    (show 0 ≤ (Module.finrank ℝ H : ℝ) from Nat.cast_nonneg _) Γ
  have hm := (ENNReal.mul_pos_iff.mp (hp.trans_le him)).2
  rw [hdim] at hm
  rw [surface, smul_apply, Measure.restrict_apply hΓ.measurableSet,
    inter_eq_self_of_subset_left hΓ.subset, smul_eq_mul]
  apply ENNReal.mul_pos_iff.mpr
  refine ⟨?_, hm⟩
  split
  · exact ENNReal.ofReal_pos.mpr (div_pos Real.pi_pos (by norm_num))
  · exact zero_lt_one

variable (D) [NeZero d]

theorem wall_patch : D.IsPatch (frontier D.carrier) := by
  refine ⟨nonempty_frontier_iff.mpr ⟨D.connected.nonempty, ?_⟩,
    univ, isOpen_univ, (inter_univ _).symm⟩
  intro he
  exact NormedSpace.unbounded_univ ℝ (Point d) (he ▸ D.bounded)

theorem surface_ne_zero : D.surface ≠ 0 := by
  intro he
  have hp := D.wall_patch.surface_pos
  rw [he, FunLike.coe_zero, Pi.zero_apply] at hp
  exact lt_irrefl _ hp

end NavierStokes.Domain
