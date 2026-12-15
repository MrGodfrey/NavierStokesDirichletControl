module

public import NavierStokes.Spaces.GeneralRellichInterior
public import NavierStokes.Spaces.NormalGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness of the unrestricted H¹ embedding into bulk L²

The ball probes work for all jets in the closure of compactly supported
jets, without a divergence constraint. A single cutoff at each scale
transfers the resulting finite nets to the unrestricted graph.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} (D : Domain d)

def H10Embed : (D.compactJetSpace (Point d)).topologicalClosure →L[ℝ] D.Velocity :=
  (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).comp
    (D.compactJetSpace (Point d)).topologicalClosure.subtypeL

theorem H10Embed_norm_le (z : (D.compactJetSpace (Point d)).topologicalClosure) :
    ‖D.H10Embed z‖ ≤ ‖z‖ := WithLp.norm_fst_le D.Velocity z.val

theorem rellich_cover {X Y F : Type*} [Nonempty X]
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

theorem H10Embed_totallyBounded {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (D.H10Embed '' closedBall 0 R) := by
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
  let T : (D.compactJetSpace (Point d)).topologicalClosure → (t → Point d) := fun u x => D.ballProbe r x.val (D.H10Embed u)
  have ht : TotallyBounded (T '' closedBall 0 R) := by
    refine (isCompact_closedBall (0 : t → Point d) (C * R)).totallyBounded.subset ?_
    rintro _ ⟨u, hu, rfl⟩
    apply mem_closedBall_zero_iff.mpr
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hR)).mpr fun x => ?_
    exact (D.ballProbe_norm_le r x.val (D.H10Embed u)).trans
      (mul_le_mul_of_nonneg_left ((D.H10Embed_norm_le u).trans (mem_closedBall_zero_iff.mp hu)) hC)
  refine rellich_cover _ _ T ht (half_pos hb) ?_
  intro u hu v hv hs
  let z := (u - v).val
  have hz : z ∈ closure (D.compactJets (Point d)) := (u-v).property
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
      change ‖D.ballProbe r y (D.H10Embed (u - v))‖ ≤ _
      rw [map_sub, map_sub, ← dist_eq_norm]
      exact (dist_le_pi_dist (T u) (T v) ⟨y, hy⟩).trans hs.le
    rw [← dist_zero_right] at h2 ⊢
    exact (dist_triangle _ (D.ballProbe r y z.fst) _).trans (by linarith only [h1, h2])
  rw [dist_eq_norm, ← map_sub]
  refine (D.norm_le_probes hz hr hb.le hp).trans_lt ?_
  have hgrad := mul_le_mul_of_nonneg_left hg hr.le
  linarith only [hsmall, hweight, hgrad]

theorem interior_comparison [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : D.gradientGraph (Point d) →L[ℝ] (D.compactJetSpace (Point d)).topologicalClosure,
      ∀ z, ‖D.H1Embed z‖^2 ≤ 2 * ‖D.H10Embed (A z)‖^2 + ε * ‖z‖^2 := by
  obtain ⟨F⟩ := D.inwardFlow_exists
  obtain ⟨B,hB⟩ := F.cutoff (E := Point d) hε
  let V := D.compactJetSpace (Point d)
  let L := B.jet D
  have hz (z : D.gradientGraph (Point d)) :
      z.val ∈ closure (D.smoothJets (Point d) : Set (D.Jet (Point d))) := by
    rw [D.closure_smoothJets]
    exact z.property
  have hL (z : D.gradientGraph (Point d)) : L z.val ∈ V.topologicalClosure := by
    have hm : L '' (D.smoothJets (Point d) : Set (D.Jet (Point d))) ⊆ D.compactJets (Point d) :=
      image_subset_iff.mpr fun x hx => (hB x hx).1
    exact closure_mono hm (mem_closure_image L.continuous.continuousAt (hz z))
  let A := (L ∘L (D.gradientGraph (Point d)).subtypeL).codRestrict V.topologicalClosure hL
  refine ⟨A, fun z => ?_⟩
  have hfst := (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).continuous
  have hc : IsClosed {x : D.Jet (Point d) |
      ‖x.fst‖^2 ≤ 2 * ‖(L x).fst‖^2 + ε * ‖x‖^2} :=
    isClosed_le (hfst.norm.pow 2) ((continuous_const.mul
      ((hfst.comp L.continuous).norm.pow 2)).add (continuous_const.mul (continuous_norm.pow 2)))
  exact closure_minimal (fun x hx => (hB x hx).2) hc (hz z)

theorem H1Embed_totallyBounded {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (D.H1Embed '' closedBall 0 R) := by
  by_cases hd : d = 0
  · subst d
    apply (Set.finite_singleton (0 : D.Velocity)).totallyBounded.subset
    rintro _ ⟨z,_,rfl⟩
    apply Set.mem_singleton_iff.mpr
    apply Lp.ext
    exact ae_of_all _ fun _ => Subsingleton.elim _ _
  let : NeZero d := ⟨hd⟩
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (half_pos (sq_pos_of_pos hε)) ((R + R)^2)
  obtain ⟨A,hA⟩ := D.interior_comparison hδ
  let T := D.H10Embed ∘L A
  have ht : TotallyBounded (T '' closedBall 0 R) := by
    refine (D.H10Embed_totallyBounded (mul_nonneg (norm_nonneg A) hR)).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨A z,mem_closedBall_zero_iff.mpr ((A.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg A))),rfl⟩
  refine rellich_cover _ _ T ht (half_pos hε) ?_
  intro u hu v hv hnear
  rw [dist_eq_norm, ← map_sub] at hnear ⊢
  have h₁ : ‖T (u-v)‖^2 < (ε/2)^2 := (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mpr hnear
  have h₂ : ‖u-v‖ ≤ R+R :=
    (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv))
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hδ.le
  have h₄ : ‖D.H1Embed (u-v)‖^2 ≤ 2 * ‖T (u-v)‖^2 + δ * ‖u-v‖^2 := hA _
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  linarith only [h₁,h₃,h₄,hsmall]

theorem H1Embed_compact : IsCompact (closure (D.H1Embed '' closedBall 0 1)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(D.H1Embed_totallyBounded zero_le_one).closure,isClosed_closure.isComplete⟩

theorem H1Embed_isCompactOperator : IsCompactOperator D.H1Embed :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall D.H1Embed.toLinearMap
    zero_lt_one).mpr D.H1Embed_compact

theorem normalEmbed_isCompactOperator (Γ : Set (Point d)) : IsCompactOperator (D.normalEmbed Γ) :=
  D.H1Embed_isCompactOperator.comp_clm (D.NormalGraph Γ).subtypeL

end
end NavierStokes.Domain
