module

public import NavierStokes.Spaces.Ball
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Smooth unit normals and finite wall measure

A regular defining function gives a smooth extension of the unit
normal locally. On sufficiently small pieces of the wall, the orthogonal
projection at a fixed point decreases distances by at most a factor two.
This bounds Hausdorff measure from above without invoking an area formula.
-/

@[expose] public section

open Set Filter MeasureTheory InnerProductSpace Submodule
open scoped ContDiff RealInnerProductSpace Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}

private theorem smooth_gradient {ρ : Point d → ℝ} (h : ContDiffAt ℝ ∞ ρ x) :
    ContDiffAt ℝ ∞ (gradient ρ) x := by
  exact (toDual ℝ (Point d)).symm.contDiff.contDiffAt.comp x
    (h.fderiv_right (m := ∞) (by simp))

/-- The normal need not itself be regular off the wall. Its restriction
to the wall agrees locally with a smooth ambient field. -/
theorem local_normal (hx : x ∈ frontier D.carrier) :
    ∃ (V : Set (Point d)) (N : Point d → Point d), IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ ∞ N V ∧ EqOn D.normal N (V ∩ frontier D.carrier) := by
  obtain ⟨U, ρ, ho, hU, hs, _, hb⟩ := D.charts x hx
  let V := U ∩ {y | gradient ρ y ≠ 0}
  have hg (y) (hy : y ∈ U) := smooth_gradient (hs.contDiffAt (ho.mem_nhds hy))
  refine ⟨V, fun y => ‖gradient ρ y‖⁻¹ • gradient ρ y, ?_, ⟨hU, (hb x ⟨hU,hx⟩).2.1⟩,
    ?_, fun y hy => (hb y ⟨hy.1.1, hy.2⟩).2.2⟩
  · refine isOpen_iff_mem_nhds.mpr fun y hy => inter_mem (ho.mem_nhds hy.1) ?_
    exact (hg y hy.1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hy.2)
  · intro y hy
    have h := hg y hy.1
    exact (((h.norm ℝ hy.2).inv (norm_ne_zero_iff.mpr hy.2)).smul h).contDiffWithinAt

variable (D)

theorem normal_contDiffOn : ContDiffOn ℝ ∞ D.normal (frontier D.carrier) := by
  intro x hx
  obtain ⟨V, N, ho, hv, hs, he⟩ := local_normal hx
  apply (hs.contDiffAt (ho.mem_nhds hv)).contDiffWithinAt.congr_of_eventuallyEq _
    (he ⟨hv, hx⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv), self_mem_nhdsWithin]
    with y hy hy' using he ⟨hy, hy'⟩

theorem normal_continuousOn : ContinuousOn D.normal (frontier D.carrier) :=
  D.normal_contDiffOn.continuousOn

theorem normal_aestronglyMeasurable : AEStronglyMeasurable D.normal D.surface :=
  (D.normal_continuousOn.aestronglyMeasurable isClosed_frontier.measurableSet).smul_measure _

theorem normal_aemeasurable : AEMeasurable D.normal D.surface :=
  D.normal_aestronglyMeasurable.aemeasurable

variable {D}

/-- The normal component of every sufficiently short local chord is
small compared with the chord length. -/
theorem wall_chord (hx : x ∈ frontier D.carrier) :
    ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V ∩ frontier D.carrier, ∀ z ∈ V ∩ frontier D.carrier,
        ‖⟪D.normal x, y-z⟫‖ ≤ ‖y-z‖ / 2 := by
  obtain ⟨U, ρ, ho, hU, hs, _, hb⟩ := D.charts x hx
  obtain ⟨_, hg, hn⟩ := hb x ⟨hU, hx⟩
  have hp := norm_pos_iff.mpr hg
  have hF := (hs.contDiffAt (ho.mem_nhds hU)).hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨A, B, hA, ha, hB, hb', h⟩ :=
    mem_nhds_prod_iff'.mp (hF.isLittleO.bound (half_pos hp))
  refine ⟨U ∩ (A ∩ B), ho.inter (hA.inter hB), ⟨hU, ha, hb'⟩, ?_⟩
  intro y hy z hz
  have hh : ‖ρ y - ρ z - fderiv ℝ ρ x (y-z)‖ ≤ ‖gradient ρ x‖ / 2 * ‖y-z‖ :=
    h (show (y,z) ∈ A ×ˢ B from ⟨hy.1.2.1, hz.1.2.2⟩)
  rw [(hb y ⟨hy.1.1, hy.2⟩).1, (hb z ⟨hz.1.1, hz.2⟩).1, sub_zero, zero_sub,
    norm_neg, ← toDual_gradient, toDual_apply_apply] at hh
  rw [hn, real_inner_smul_left, norm_mul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_le_iff₀ hp]
  linarith only [hh]

theorem wall_projection (hx : x ∈ frontier D.carrier) :
    let P := (ℝ ∙ D.normal x)ᗮ.orthogonalProjectionOnto
    ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V ∩ frontier D.carrier, ∀ z ∈ V ∩ frontier D.carrier,
        dist y z ≤ 2 * dist (P y) (P z) := by
  obtain ⟨V, ho, hv, h⟩ := wall_chord hx
  refine ⟨V, ho, hv, ?_⟩
  intro y hy z hz
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, orthogonalProjectionOnto_orthogonal]
  change ‖y-z‖ ≤ 2 * ‖y-z - (ℝ ∙ D.normal x).starProjection (y-z)‖
  rw [starProjection_unit_singleton ℝ (D.normal_unit hx)]
  have hh := norm_sub_norm_le (y-z) (⟪D.normal x, y-z⟫ • D.normal x)
  rw [norm_smul, D.normal_unit hx, mul_one] at hh
  linarith only [hh, h y hy z hz]

private theorem measure_of_projection {S : Set (Point d)} (hS : S ⊆ frontier D.carrier)
    {H : Submodule ℝ (Point d)} {P : Point d →L[ℝ] H}
    (hP : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ 2 * dist (P y) (P z)) :
    Measure.hausdorffMeasure (Module.finrank ℝ H : ℝ) S < ⊤ := by
  have inj : InjOn P S := by
    intro y hy z hz he
    have h := hP y hy z hz
    rw [he, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have hL : LipschitzOnWith 2 (Function.invFunOn P S) (P '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [inj.leftInvOn_invFunOn ha, inj.leftInvOn_invFunOn hb]
    simpa using hP a ha b hb
  have hd : 0 ≤ (Module.finrank ℝ H : ℝ) := Nat.cast_nonneg _
  have hu := hL.hausdorffMeasure_image_le hd
  rw [inj.invFunOn_image Subset.rfl] at hu
  refine hu.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd
    ENNReal.coe_ne_top) ?_)
  exact ((measure_mono (image_mono hS)).trans_lt
    ((D.compact_boundary.image P.continuous).measure_lt_top))

variable [NeZero d]

theorem wall_locally_finite (hx : x ∈ frontier D.carrier) :
    ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧
      Measure.hausdorffMeasure ((d : ℝ) - 1) (V ∩ frontier D.carrier) < ⊤ := by
  obtain ⟨V, ho, hv, hP⟩ := wall_projection hx
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let _ : Fact (Module.finrank ℝ (Point d) = (d-1)+1) :=
    ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hd]⟩
  have hn : D.normal x ≠ 0 := norm_ne_zero_iff.mp (by rw [D.normal_unit hx]; exact one_ne_zero)
  have h := measure_of_projection (D := D) inter_subset_right hP
  rw [finrank_orthogonal_span_singleton (n := d-1) hn, Nat.cast_sub hd, Nat.cast_one] at h
  exact ⟨V, ho, hv, h⟩

variable (D)

theorem wall_measure_lt_top :
    Measure.hausdorffMeasure ((d : ℝ) - 1) (frontier D.carrier) < ⊤ := by
  choose V ho hv hf using fun x : frontier D.carrier => wall_locally_finite x.property
  have cover : frontier D.carrier ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hv _⟩
  obtain ⟨t, ht⟩ := D.compact_boundary.elim_finite_subcover V ho cover
  have hsub : frontier D.carrier ⊆ ⋃ i ∈ (t : Set _), (V i ∩ frontier D.carrier) := by
    intro x hx
    obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨i, hi, he, hx⟩
  exact (measure_mono hsub).trans_lt
    (measure_biUnion_lt_top t.finite_toSet (fun i _ => hf i))

instance surface_finite : IsFiniteMeasure D.surface where
  measure_univ_lt_top := by
    rw [surface, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    apply ENNReal.mul_lt_top _ D.wall_measure_lt_top
    split
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.one_lt_top

theorem normal_memLp (p : ENNReal) : MemLp D.normal p D.surface := by
  apply MemLp.of_bound D.normal_aestronglyMeasurable 1
  filter_upwards [D.ae_boundary] with x hx using (D.normal_unit hx).le

end NavierStokes.Domain
