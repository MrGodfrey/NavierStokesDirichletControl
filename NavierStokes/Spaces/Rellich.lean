module

public import NavierStokes.Spaces.ProbeEstimate
public import NavierStokes.Spaces.Variation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import NavierStokes.Energy.CompactTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness of the physical zero-trace velocity embedding

Use a finite net in the domain and a second finite net for the resulting
vectors of ball integrals. The gradient bound controls the error from
moving the center, while the translation estimate controls the error
from probing only the local mean. The constants may depend on the radius.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

private theorem cover_from_samples {X Y F : Type*} [Nonempty X]
    [MetricSpace Y] [MetricSpace F] (s : Set X) (I : X → Y) (T : X → F)
    (ht : TotallyBounded (T '' s)) {ε η : ℝ} (hη : 0 < η)
    (h : ∀ u ∈ s, ∀ v ∈ s, dist (T u) (T v) < η → dist (I u) (I v) < ε) :
    ∃ t : Set Y, t.Finite ∧ I '' s ⊆ ⋃ y ∈ t, ball y ε := by
  classical
  obtain ⟨t, ht', hfin, hcover⟩ := finite_approx_of_totallyBounded ht η hη
  have hpre : ∀ p ∈ t, ∃ v ∈ s, T v = p := fun _ hp => ht' hp
  choose! g hgs hg using hpre
  refine ⟨(I ∘ g) '' t, hfin.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨p, hp, hnear⟩ := Set.mem_iUnion₂.mp (hcover ⟨u, hu, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨I (g p), ⟨p, hp, rfl⟩, mem_ball.mpr (h u hu _ (hgs p hp) ?_)⟩
  rw [hg p hp]
  exact mem_ball.mp hnear

theorem VEmbed_totallyBounded {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (D.VEmbed '' closedBall 0 R) := by
  classical
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt (half_pos hε) (R + R)
  obtain ⟨b, hb, hweight⟩ := exists_pos_mul_lt (half_pos hε) (D.probeWeight r)
  let C := ballProbeNorm d (Point d) r
  have hC : 0 ≤ C := ballProbeNorm_nonneg r
  obtain ⟨ρ, hρ, hnear⟩ := exists_pos_mul_lt (half_pos hb) (C * (R + R))
  obtain ⟨t, _, hfin, hcover⟩ :=
    finite_approx_of_totallyBounded D.compact_closure.totallyBounded ρ hρ
  let _ := hfin.fintype
  let T : D.VGraph → (t → Point d) := fun u x => D.ballProbe r x.val (D.VEmbed u)
  have ht : TotallyBounded (T '' closedBall 0 R) := by
    refine (isCompact_closedBall (0 : t → Point d) (C * R)).totallyBounded.subset ?_
    rintro _ ⟨u, hu, rfl⟩
    apply mem_closedBall_zero_iff.mpr
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hR)).mpr fun x => ?_
    exact (D.ballProbe_norm_le r x.val (D.VEmbed u)).trans
      (mul_le_mul_of_nonneg_left ((D.VEmbed_norm_le u).trans (mem_closedBall_zero_iff.mp hu)) hC)
  refine cover_from_samples _ _ T ht (half_pos hb) ?_
  intro u hu v hv hs
  let z := (u - v).val
  have hz : z ∈ closure (D.compactJets (Point d)) := (u-v).property.1.2
  have hg : ‖z.snd‖ ≤ R + R := by
    refine (WithLp.norm_snd_le D.Velocity z).trans ?_
    change ‖u - v‖ ≤ R + R
    exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hu)
      (mem_closedBall_zero_iff.mp hv))
  have hp (x : Point d) (hx : x ∈ D.carrier) : ‖D.ballProbe r x z.fst‖ ≤ b := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (subset_closure hx))
    have hdist : dist x y ≤ ρ := (mem_ball.mp hxy).le
    have h1 : dist (D.ballProbe r x z.fst) (D.ballProbe r y z.fst) ≤ b / 2 := by
      refine (D.ballProbe_dist_le r x y hz).trans ?_
      calc
        _ ≤ C * (ρ * (R + R)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hdist hg (norm_nonneg _) hρ.le) hC
        _ = C * (R + R) * ρ := by ring
        _ ≤ _ := hnear.le
    have h2 : ‖D.ballProbe r y z.fst‖ ≤ b / 2 := by
      change ‖D.ballProbe r y (D.VEmbed (u - v))‖ ≤ _
      rw [map_sub, map_sub, ← dist_eq_norm]
      exact (dist_le_pi_dist (T u) (T v) ⟨y, hy⟩).trans hs.le
    rw [← dist_zero_right] at h2 ⊢
    exact (dist_triangle _ (D.ballProbe r y z.fst) _).trans (by linarith only [h1, h2])
  rw [dist_eq_norm, ← map_sub]
  refine (D.norm_le_probes hz hr hb.le hp).trans_lt ?_
  have hgrad := mul_le_mul_of_nonneg_left hg hr.le
  linarith only [hsmall, hweight, hgrad]

theorem VEmbed_compact_ball {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closure (D.VEmbed '' closedBall 0 R)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(D.VEmbed_totallyBounded hR).closure, isClosed_closure.isComplete⟩

/-- The compactness input for uniform Galerkin tails. -/
theorem VEmbed_compact : IsCompact (closure (D.VEmbed '' closedBall 0 1)) :=
  D.VEmbed_compact_ball zero_le_one

theorem VEmbed_isCompactOperator : IsCompactOperator D.VEmbed :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall D.VEmbed.toLinearMap
    zero_lt_one).mpr D.VEmbed_compact

/-- The Galerkin error on V is uniformly small over all test velocities
and later truncations. Only bulk contraction is required of the maps. -/
theorem VEmbed_uniform_tails (P : ℕ → D.Velocity →L[ℝ] D.Velocity)
    (hP : ∀ k, ‖P k‖ ≤ 1) (V : ℕ → Submodule ℝ D.VGraph)
    (hmono : Monotone V) (hdense : Dense (⋃ k, (V k : Set D.VGraph)))
    (hfix : ∀ k, ∀ w ∈ V k, P k (D.VEmbed w) = D.VEmbed w) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ w : D.VGraph, ‖D.VEmbed w - P k (D.VEmbed w)‖ ≤ ε * ‖w‖ :=
  Energy.compact_tails D.VEmbed P D.VEmbed_compact hP
    (Energy.tendsto_of_dense_galerkin D.VEmbed P hP V hmono hdense hfix) hε

end NavierStokes.Domain
