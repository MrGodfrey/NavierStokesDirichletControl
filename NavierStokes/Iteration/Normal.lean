module

public import NavierStokes.Iteration.NormalBounds

/-!
# Normal wall tracking through infinitely many controlled intervals

Ambient representatives of the scalar controls may be nonzero off the
wall. Their common compact spatial support need only meet the wall in
the prescribed subpatch.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)
  {d : ℕ} [NeZero d] {D : Domain d} {T : ℝ} {K Γ Γ₀ : Set (Point d)}
  {ζ : ℕ → SpaceTime d → ℝ} {g : ℕ → ℝ → D.Wall ℝ}

theorem wall_series (hK : IsCompact K) (hΓ : K ∩ frontier D.carrier ⊆ Γ₀)
    (hζ : ∀ j, InteriorControl K (s.time j) (s.time (j+1)) (ζ j))
    (hd : ∀ j k, k ≤ s.m j → ∀ z : SpaceTime d, z.1 ∈ Ioo (s.time j) (s.time (j+1)) →
      ‖iteratedFDeriv ℝ k (ζ j) z‖ ≤ s.h j)
    (he : ∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) →
      ⇑(g j t) =ᵐ[D.surface] fun y => ζ j (t,y)) :
    ∃ c : ℝ → D.Wall ℝ, D.SmoothBoundaryControl Γ₀ 0 L c ∧
      (∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) → g j t = c t) ∧
      (∀ t, s.stop ≤ t → c t = 0) := by
  obtain ⟨f,hf,hi,hz⟩ := s.control_series hK hζ hd
  have hm (t : ℝ) : MemLp (fun y => f (t,y)) 2 D.surface := by
    have hc : Continuous (fun y => f (t,y)) :=
      hf.1.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M,hM⟩ := D.compact_boundary.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M (D.ae_boundary.mono hM)
  let c := fun t => (hm t).toLp _
  refine ⟨c,⟨f,hf.1,hf.2.1,?_,fun t => (hm t).coeFn_toLp⟩,?_,?_⟩
  · have hsub : D.wallSupport f ⊆ tsupport f ∩ Prod.snd ⁻¹' frontier D.carrier :=
      closure_minimal (fun _ h => ⟨subset_closure h.2,h.1⟩)
        ((isClosed_tsupport _).inter (isClosed_frontier.preimage continuous_snd))
    intro z h
    obtain ⟨ht,hb⟩ := hsub h
    exact ⟨(hf.2.2 ht).1,hΓ ⟨(hf.2.2 ht).2,hb⟩⟩
  · intro j t ht
    apply Lp.ext
    refine (he j t ht).trans ?_
    filter_upwards [(hm t).coeFn_toLp] with y hy
    exact (hi j t ht y).trans hy.symm
  · intro t ht
    apply Lp.ext
    refine (hm t).coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 D.surface] with y hy
    exact (hz t ht y).trans hy.symm

variable {w : ℕ → D.Path} {v : D.Path} {x : ℕ → D.Velocity} {δ : ℕ → ℝ}

theorem normal (hK : IsCompact K) (hΓ : K ∩ frontier D.carrier ⊆ Γ₀) (hT : L ≤ T)
    (hζ : ∀ j, InteriorControl K (s.time j) (s.time (j+1)) (ζ j))
    (hd : ∀ j k, k ≤ s.m j → ∀ z : SpaceTime d, z.1 ∈ Ioo (s.time j) (s.time (j+1)) →
      ‖iteratedFDeriv ℝ k (ζ j) z‖ ≤ s.h j)
    (he : ∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) →
      ⇑(g j t) =ᵐ[D.surface] fun y => ζ j (t,y))
    (hp : ∀ j, D.NormalControlled Γ (x j) (g j) (w j) (s.time j) (s.time (j+1)))
    (hj : ∀ j, w j (s.time (j+1)) = x (j+1))
    (hv : D.Free v 0 T) (hc : ContinuousWithinAt v (Icc 0 T) s.stop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ j t, t ∈ s.cell j → ‖w j t - v t‖ ≤ δ j)
    {M : ℝ} (hM : ∀ j, ∀ᵐ t ∂timeMeasure (s.time j) (s.time (j+1)),
      D.SmallH1 (w j t - v t) M) :
    ∃ (c : ℝ → D.Wall ℝ) (u : D.Path), D.SmoothBoundaryControl Γ₀ 0 L c ∧
      D.NormalControlled Γ (x 0) c u 0 T ∧
      (∀ t, s.stop ≤ t → u t = v t) ∧
      (∀ j, EqOn u (w j) (Icc (s.time j) (s.time (j+1)))) ∧
      (∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) → g j t = c t) := by
  obtain ⟨c,hc',he',hz⟩ := s.wall_series hK hΓ hζ hd he
  have ht : s.stop < T := s.fits.trans_le hT
  have hf := s.normal_follow hp hj (c := c)
    (fun j => ae_restrict_of_forall_mem measurableSet_Ioo (he' j))
    (hc.mono (Icc_subset_Icc le_rfl ht.le)) hδ hb (s.gradient_summable hT hp hv hM)
  have hr := hv.restart_strong ⟨s.stop_pos.le,ht.le⟩ hc
  exact ⟨c,s.follow w v,hc',s.normal_tail hf ht hr hz,fun _ => s.follow_after w v,
    s.follow_closed v (fun j => (hj j).trans (hp (j+1)).initial.symm),he'⟩

end NavierStokes.Iteration.Schedule
