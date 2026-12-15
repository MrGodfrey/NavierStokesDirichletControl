module

public import NavierStokes.Layers.InnerGap
public import NavierStokes.Three.Estimate
public import NavierStokes.Remainder.Envelope
import Mathlib.Tactic.Linarith

/-! # A vanishing adjoint has rank-one spatial gradient at the wall -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Domain.TubeWidth

variable {D : Domain 3} (T : D.TubeWidth) {x : Point 3}
  {t A : ℝ} {I J : Set ℝ} {F : SpaceTime 3 → Point 3}

theorem depth_le_dist :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D.carrier ∩ T.core, T.depth x ≤ C * D.wallDist x := by
  let G := fun x => x - T.base x
  have hg : ContDiff ℝ ∞ G := contDiff_id.sub T.base_smooth
  obtain ⟨R,hR⟩ := D.compact_closure.isBounded.subset_closedBall (0 : Point 3)
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : Point 3) R).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 L,le_max_left ..,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := D.compact_boundary.exists_infDist_eq_dist D.wall_patch.1 x
  have h := (convex_closedBall (0 : Point 3) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.differentiable (by simp) z) hL
    (hR (frontier_subset_closure hy)) (hR (subset_closure hx.1))
  have h₁ : G y = 0 := by
    unfold G
    rw [(T.base_eq (T.core_wall hy)).self_of_nhds,T.foot_wall hy,sub_self]
  have h₂ : G x = T.depth x • T.inward x := by
    unfold G
    rw [(T.base_eq hx.2).self_of_nhds,sub_eq_iff_eq_add',T.reconstruct (T.core_subset hx.2)]
  rw [h₁,h₂,sub_zero,norm_smul,T.inward_norm (T.core_subset hx.2),mul_one,
    Real.norm_of_nonneg (T.depth_pos (T.core_subset hx.2) hx.1).le,← dist_eq_norm,← he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) Metric.infDist_nonneg)

def jointD (D : Domain 3) (I : Set ℝ) (F : SpaceTime 3 → Point 3) :=
  fderivWithin ℝ F (I ×ˢ closure D.carrier)

include T in
theorem tangent_zero (ht : t ∈ I)
    (hs : ContDiffOn ℝ ∞ F (I ×ˢ closure D.carrier))
    (hz : ∀ y ∈ frontier D.carrier, F (t,y) = 0) (hx : x ∈ frontier D.carrier)
    (u : Point 3) :
    jointD D I F (t,x) (0,wallProjection (D.normal x) u) = 0 := by
  let g (y : Point 3) : SpaceTime 3 := (t,T.foot y)
  have hm := T.wall_subset hx
  have he : g x = (t,x) := by simp [g,T.foot_wall hx]
  have hd : HasFDerivWithinAt F (jointD D I F (g x)) (I ×ˢ closure D.carrier) (g x) :=
    (hs.differentiableOn (by simp) _ (by rw [he]; exact ⟨ht,frontier_subset_closure hx⟩)).hasFDerivWithinAt
  have hg := (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk
    ((T.foot_smooth hm).differentiableAt (by simp)).hasFDerivAt
  have ht' : ∀ᶠ y in 𝓝 x, g y ∈ I ×ˢ closure D.carrier :=
    (T.isOpen_tube.eventually_mem hm).mono fun _ hy => ⟨ht,T.foot_closure hy⟩
  have hh := hd.comp_hasFDerivAt (f := g) x hg ht'
  have hw : F ∘ g =ᶠ[𝓝 x] fun _ => 0 :=
    (T.isOpen_tube.eventually_mem hm).mono fun _ hy => hz _ (T.foot_mem hy)
  have h := DFunLike.congr_fun (hh.fderiv.symm.trans hw.fderiv_eq) u
  simpa [he,T.foot_deriv_wall hx] using h

theorem normal_travel (s : T.Sample J) (ho : IsOpen I) (ht : t ∈ I)
    (hs : ContDiffOn ℝ ∞ F (I ×ˢ closure D.carrier))
    (h₂ : ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ 2 F (I ×ˢ closure D.carrier) (t,x)‖ ≤ A) :
    ‖jointD D I F (t,s.x) - jointD D I F (t,T.foot s.x)‖ ≤ A * T.depth s.x := by
  let g (r : ℝ) : SpaceTime 3 := (t,D.tubePoint r (T.foot s.x))
  let K := I ×ˢ closure D.carrier
  have hu : UniqueDiffOn ℝ K := ho.uniqueDiffOn.prod D.uniqueDiffOn_closure
  have hh : ContDiffOn ℝ ∞ (jointD D I F) K := hs.fderivWithin hu (by simp)
  have hm : MapsTo g (Icc 0 (T.depth s.x)) K := fun _ hr => ⟨ht,(s.segment hr).2⟩
  have hg (r) : HasDerivAt g (0,T.inward s.x) r :=
    (hasDerivAt_const r t).prodMk (D.tubePoint_deriv _ _)
  have hd r (hr : r ∈ Icc 0 (T.depth s.x)) :=
    ((hh.differentiableOn (by simp) _ (hm hr)).hasFDerivWithinAt).comp_hasDerivWithinAt r
      (hg r).hasDerivWithinAt hm
  have hb r (hr : r ∈ Icc 0 (T.depth s.x)) :
      ‖fderivWithin ℝ (jointD D I F) K (g r) (0,T.inward s.x)‖ ≤ A := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Prod.norm_def,norm_zero,T.inward_norm s.tube,max_eq_right zero_le_one,mul_one]
    have h := h₂ _ (s.segment hr).2
    change ‖iteratedFDerivWithin ℝ (1+1) F K (g r)‖ ≤ A at h
    rw [← norm_iteratedFDerivWithin_fderivWithin hu (hm hr),
      norm_iteratedFDerivWithin_one _ (hu _ (hm hr))] at h
    exact h
  have h := (convex_Icc (0:ℝ) (T.depth s.x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr s.depth_pos.le) (right_mem_Icc.mpr s.depth_pos.le)
  simpa only [Function.comp_apply,g,T.tubePoint_coords s.tube,D.tubePoint_zero,
    sub_zero,Real.norm_of_nonneg s.depth_pos.le] using h

end NavierStokes.Three
