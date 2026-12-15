module

public import NavierStokes.Potential.WallTransportFlow

/-! Joint continuity in starting time, evaluation time and initial position. -/

@[expose] public section

open Set Metric Topology Filter
open scoped NNReal

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U X : ℝ → Point d → Point d}

namespace IsWallField

variable (h : D.IsWallField U)

theorem time_bound (h : D.IsWallField U) (l r : ℝ) :
    ∃ K : ℝ≥0, ∀ (a : ℝ) (x : Point d), x ∈ closure D.carrier →
      ∀ t ∈ Icc l r, ∀ s ∈ Icc l r,
      dist (h.evolve a t x) (h.evolve a s x) ≤ K * dist t s := by
  obtain ⟨K,hK⟩ := h.bounds l r
  refine ⟨K,fun a x hx t ht s hs => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => h.evolve a t x) (f' := fun t => U t (h.evolve a t x))
    (fun t _ => ((h.flow a).deriv x hx t).hasDerivWithinAt)
    (fun t ht => (hK t ht).2 _ ((h.flow a).stays x hx t)) hs ht

theorem spatial_bound (h : D.IsWallField U) (a t : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (h.evolve a t) (closure D.carrier) := by
  obtain ⟨K,hK⟩ := h.trajectory_bound a t
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have he := hK (fun s => h.evolve a s x) (fun s => h.evolve a s y)
    (fun s => ⟨(h.flow a).deriv _ hx s,(h.flow a).stays _ hx s⟩)
    (fun s => ⟨(h.flow a).deriv _ hy s,(h.flow a).stays _ hy s⟩)
  rw [(h.flow a).initial _ hx,(h.flow a).initial _ hy] at he
  exact he

theorem joint : ContinuousOn (fun p : ℝ × ℝ × Point d => h.evolve p.1 p.2.1 p.2.2)
    (univ ×ˢ univ ×ˢ closure D.carrier) := by
  rintro ⟨a,t,x⟩ ⟨_,_,hx⟩
  obtain ⟨A,hA⟩ := h.time_bound (a-1) (a+1)
  obtain ⟨B,hB⟩ := h.time_bound (t-1) (t+1)
  obtain ⟨C,hC⟩ := h.spatial_bound a t
  let R := fun p : ℝ × ℝ × Point d =>
    (B:ℝ) * dist p.2.1 t + C * ((A:ℝ) * dist a p.1 + dist p.2.2 x)
  have hr : Continuous R := by unfold R; fun_prop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : R (a,t,x) < ε := by simpa [R]
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hr.tendsto _).eventually (gt_mem_nhds ht)),
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt
      (Icc_mem_nhds (show a-1 < a by linarith) (show a < a+1 by linarith))),
    mem_nhdsWithin_of_mem_nhds ((continuous_fst.comp continuous_snd).continuousAt
      (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))),
    self_mem_nhdsWithin] with p hp ha ht' hs
  have hy := hs.2.2
  have he := hA p.1 p.2.2 hy a ⟨by linarith,by linarith⟩ p.1 ha
  rw [(h.flow p.1).initial _ hy] at he
  refine lt_of_le_of_lt ?_ (show R p < ε from hp)
  refine (dist_triangle _ (h.evolve p.1 t p.2.2) _).trans (add_le_add
    (hB _ _ hy _ ht' t ⟨by linarith,by linarith⟩) ?_)
  rw [← h.compose p.1 a t hy]
  exact (hC.dist_le_mul _ ((h.flow p.1).stays _ hy a) _ hx).trans
    (mul_le_mul_of_nonneg_left ((dist_triangle _ p.2.2 x).trans (add_le_add he le_rfl)) C.2)

end IsWallField

theorem IsWallFlow.joint {a : ℝ} (H : D.IsWallFlow U a X) (h : D.IsWallField U) :
    ContinuousOn (Function.uncurry X) (univ ×ˢ closure D.carrier) := by
  have hs := h.joint.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun p => (a,p)) (univ ×ˢ closure D.carrier) (univ ×ˢ univ ×ˢ closure D.carrier)
      from fun _ hp => ⟨mem_univ _,hp⟩)
  exact hs.congr fun p hp => H.eq_evolve h _ hp.2

end NavierStokes.Domain
